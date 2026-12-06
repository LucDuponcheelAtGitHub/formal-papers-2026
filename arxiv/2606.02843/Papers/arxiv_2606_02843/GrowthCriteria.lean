module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Gábriel, Máté Jánosik, Dávid
   Melján, Benedek Nádor, "The extensible no-$(k(n)+1)$-in-line problem", arXiv:2606.02843v1,
   https://arxiv.org/abs/2606.02843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_02843.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth-Rate Criteria and Asymptotic Density Upper Bounds

This module formalizes the growth-rate criteria and step-size asymptotic density upper bounds for
extensible no-$(k(n)+1)$-in-line configurations under standard Lean axioms:

1. The diagonal-tiling sum inequality bounding $\sum_{i=1}^{m-1} 2(1 - i \varepsilon) k(i n_0)$ by
   $m(1 + \varepsilon) k(m n_0)$ whenever $|S \cap [1, i n_0]^2| \ge (1 - \varepsilon) i n_0
   k(i n_0)$ for $1 \le i \le m$.
2. Polynomial lower-growth criteria showing that density at least $0.897$ forces $k(n) =
   \Omega(n^c)$ for an absolute constant $c > 0$ (hence constant limiters, including general
   position $k = 2$, have density strictly below $0.897$), and that density $1$ forces
   $k(n) = \Omega(n^c)$ for every $c < 1$.
3. Asymptotic density upper bounds comparing consecutive or shifted subgrids $[1, n]^2 \subseteq
   [1, n + f(n)]^2$, covering general step functions $f : \mathbb{N} \to \mathbb{N}$, sublinear
   steps $f(n) = o(n)$, unit steps $f(n) = 1$, and linear steps $\lfloor c n \rfloor - n$ for
   $c \in (1, 2)$.

## Main declarations

- `Papers.arxiv_2606_02843.diagonal_tiling_sum_bound`: recursive diagonal-tiling inequality on
  $m \times m$ blocks of side length $n_0$.
- `Papers.arxiv_2606_02843.exists_omega_pow_of_density_ge_897`,
  `Papers.arxiv_2606_02843.omega_pow_of_density_ge_897`: density $\ge 0.897$ implies
  $k(n) = \Omega(n^c)$ for an absolute constant $c > 0$.
- `Papers.arxiv_2606_02843.pointSetDensity_lt_897_of_const`,
  `Papers.arxiv_2606_02843.NoThreeInLine.pointSetDensity_lt_897`: constant limiters and
  no-three-in-line sets have asymptotic density strictly below $0.897$.
- `Papers.arxiv_2606_02843.omega_pow_of_density_eq_one`: density $1$ implies $k(n) = \Omega(n^c)$
  for every $c < 1$.
- `Papers.arxiv_2606_02843.pointSetDensity_le_liminf_step`,
  `Papers.arxiv_2606_02843.pointSetDensity_le_liminf_step_of_isLittleO`,
  `Papers.arxiv_2606_02843.pointSetDensity_le_liminf_ratio`,
  `Papers.arxiv_2606_02843.pointSetDensity_le_liminf_mul_floor`: step-size and consecutive-ratio
  upper bounds on `pointSetDensity`.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Eq. (3.1) (lines 953–970): `diagonal_tiling_sum_bound`.
  - Theorem 1.6 (lines 245–247) and Theorem 3.1 (lines 946–1000):
    `exists_omega_pow_of_density_ge_897`, `omega_pow_of_density_ge_897`.
  - Corollary / discussion (lines 249, 1004): `pointSetDensity_lt_897_of_const`,
    `NoThreeInLine.pointSetDensity_lt_897`.
  - Theorem 3.2 (lines 1008–1042): `omega_pow_of_density_eq_one`.
  - Lemma 3.3 (lines 1047–1054): `pointSetDensity_le_liminf_ratio`.
  - Lemma 3.4 (lines 1056–1068): `pointSetDensity_le_liminf_step`,
    `pointSetDensity_le_liminf_step_of_isLittleO`, `pointSetDensity_le_liminf_mul_floor`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Finset Set
open scoped Asymptotics Topology

/-! ### Diagonal-Tiling Sum Bound -/

private lemma card_filter_rect_vert_le {S : Set (ℤ × ℤ)} {k : ℕ → ℝ} [DecidablePred (· ∈ S)]
    (hS : IsNoKPlusOneInLine S k) {b : ℕ} (hb : 1 ≤ b) (I J : Finset ℤ)
    (hI : ∀ x ∈ I, 1 ≤ x ∧ x ≤ (b : ℤ)) (hJ : ∀ y ∈ J, 1 ≤ y ∧ y ≤ (b : ℤ)) :
    (((I ×ˢ J).filter (· ∈ S)).card : ℝ) ≤ (I.card : ℝ) * k b := by
  classical
  let colFn (x : ℤ) : Finset (ℤ × ℤ) :=
    (gridSquare b).filter fun p ↦ p ∈ S ∧ toRealPlane p ∈ verticalLine (x : ℝ)
  have hsub : (I ×ˢ J).filter (· ∈ S) ⊆ I.biUnion colFn := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hxI, hyJ⟩, hpS⟩
    have hx := hI p.1 hxI
    have hy := hJ p.2 hyJ
    refine Finset.mem_biUnion.mpr ⟨p.1, hxI, ?_⟩
    simp only [colFn, Finset.mem_filter, mem_gridSquare, mem_verticalLine, toRealPlane_fst]
    exact ⟨⟨hx.1, hx.2, hy.1, hy.2⟩, hpS, trivial⟩
  have hcard : (((I ×ˢ J).filter (· ∈ S)).card : ℝ) ≤ ∑ x ∈ I, ((colFn x).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hcard.trans ?_
  calc
    ∑ x ∈ I, ((colFn x).card : ℝ) ≤ ∑ _x ∈ I, k b := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      change (((gridSquare b).filter fun p ↦ p ∈ S ∧
        toRealPlane p ∈ verticalLine (x : ℝ)).card : ℝ) ≤ k b
      rw [← lineGridCount_eq_card_filter]
      exact isNoKPlusOneInLine_iff.mp hS b hb (verticalLine (x : ℝ))
        (isPlaneLine_verticalLine (x : ℝ))
    _ = (I.card : ℝ) * k b := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma card_filter_rect_horiz_le {S : Set (ℤ × ℤ)} {k : ℕ → ℝ} [DecidablePred (· ∈ S)]
    (hS : IsNoKPlusOneInLine S k) {b : ℕ} (hb : 1 ≤ b) (I J : Finset ℤ)
    (hI : ∀ x ∈ I, 1 ≤ x ∧ x ≤ (b : ℤ)) (hJ : ∀ y ∈ J, 1 ≤ y ∧ y ≤ (b : ℤ)) :
    (((I ×ˢ J).filter (· ∈ S)).card : ℝ) ≤ (J.card : ℝ) * k b := by
  classical
  let rowFn (y : ℤ) : Finset (ℤ × ℤ) :=
    (gridSquare b).filter fun p ↦ p ∈ S ∧ toRealPlane p ∈ slopeInterceptLine 0 (y : ℝ)
  have hsub : (I ×ˢ J).filter (· ∈ S) ⊆ J.biUnion rowFn := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hxI, hyJ⟩, hpS⟩
    have hx := hI p.1 hxI
    have hy := hJ p.2 hyJ
    refine Finset.mem_biUnion.mpr ⟨p.2, hyJ, ?_⟩
    simp only [rowFn, Finset.mem_filter, mem_gridSquare, mem_slopeInterceptLine,
      toRealPlane_fst, toRealPlane_snd, zero_mul, zero_add]
    exact ⟨⟨hx.1, hx.2, hy.1, hy.2⟩, hpS, trivial⟩
  have hcard : (((I ×ˢ J).filter (· ∈ S)).card : ℝ) ≤ ∑ y ∈ J, ((rowFn y).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hcard.trans ?_
  calc
    ∑ y ∈ J, ((rowFn y).card : ℝ) ≤ ∑ _y ∈ J, k b := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      change (((gridSquare b).filter fun p ↦ p ∈ S ∧
        toRealPlane p ∈ slopeInterceptLine 0 (y : ℝ)).card : ℝ) ≤ k b
      rw [← lineGridCount_eq_card_filter]
      exact isNoKPlusOneInLine_iff.mp hS b hb (slopeInterceptLine 0 (y : ℝ))
        (isPlaneLine_slopeInterceptLine 0 (y : ℝ))
    _ = (J.card : ℝ) * k b := by simp [Finset.sum_const, nsmul_eq_mul]

private def diagTile (n₀ i : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc ((((i - 1) * n₀ : ℕ) : ℤ) + 1) ((i * n₀ : ℕ) : ℤ) ×ˢ
    Finset.Icc ((((i - 1) * n₀ : ℕ) : ℤ) + 1) ((i * n₀ : ℕ) : ℤ)

private lemma diagTile_lower_bound {S : Set (ℤ × ℤ)} {k : ℕ → ℝ} [DecidablePred (· ∈ S)]
    (hS : IsNoKPlusOneInLine S k) {n₀ m i : ℕ} (hn₀ : 1 ≤ n₀) (hi1 : 1 ≤ i) (him : i ≤ m)
    {ε : ℝ}
    (hdens : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      (1 - ε) * ((j * n₀ : ℕ) : ℝ) * k (j * n₀) ≤ (gridCount S (j * n₀) : ℝ)) :
    ((((i - 1 : ℕ) : ℝ) * (1 - ε) * k ((i - 1) * n₀) -
        (((i : ℝ) * (1 - ε) * k (i * n₀)) - 2 * (1 - (i : ℝ) * ε) * k (i * n₀))) * (n₀ : ℝ)) ≤
      (((diagTile n₀ i).filter (· ∈ S)).card : ℝ) := by
  let a : ℕ := (i - 1) * n₀
  let b : ℕ := i * n₀
  have hb1 : 1 ≤ b := Nat.mul_pos hi1 hn₀
  have hab : a + n₀ = b := by
    dsimp [a, b]
    calc
      (i - 1) * n₀ + n₀ = ((i - 1) + 1) * n₀ := by ring
      _ = i * n₀ := by rw [Nat.sub_add_cancel hi1]
  have hab_le : a ≤ b := by omega
  let I₁ : Finset ℤ := Finset.Icc 1 (a : ℤ)
  let I₂ : Finset ℤ := Finset.Icc ((a : ℤ) + 1) (b : ℤ)
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [I₁, I₂, Finset.mem_Icc] at hx₁ hx₂
    omega
  have hunion : I₁ ∪ I₂ = Finset.Icc 1 (b : ℤ) := by
    ext x
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_Icc]
    omega
  have hI₁_bounds : ∀ x ∈ I₁, 1 ≤ x ∧ x ≤ (b : ℤ) := by
    intro x hx
    simp only [I₁, Finset.mem_Icc] at hx
    exact ⟨hx.1, hx.2.trans (Int.ofNat_le.mpr hab_le)⟩
  have hIb_bounds : ∀ x ∈ Finset.Icc (1 : ℤ) (b : ℤ), 1 ≤ x ∧ x ≤ (b : ℤ) := by
    intro x hx
    exact Finset.mem_Icc.mp hx
  have hI₁_card : I₁.card = a := by
    rw [Int.card_Icc]
    omega
  let R₁₁ : Finset (ℤ × ℤ) := I₁ ×ˢ I₁
  let R₁₂ : Finset (ℤ × ℤ) := I₁ ×ˢ I₂
  let R₂₁ : Finset (ℤ × ℤ) := I₂ ×ˢ I₁
  let R₂₂ : Finset (ℤ × ℤ) := I₂ ×ˢ I₂
  have hR₂₂ : R₂₂ = diagTile n₀ i := rfl
  have hR₁₁ : R₁₁ = gridSquare a := by rw [gridSquare_def]
  have hsq_b : gridSquare b = (R₁₁ ∪ R₁₂) ∪ (R₂₁ ∪ R₂₂) := by
    ext p
    simp only [gridSquare_def, R₁₁, R₁₂, R₂₁, R₂₂, ← hunion, Finset.mem_product,
      Finset.mem_union]
    tauto
  have hd_left : Disjoint R₁₁ R₁₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp₁).2 (Finset.mem_product.mp hp₂).2
  have hd_right : Disjoint R₂₁ R₂₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp₁).2 (Finset.mem_product.mp hp₂).2
  have hd_lr : Disjoint (R₁₁ ∪ R₁₂) (R₂₁ ∪ R₂₂) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hx₁ : p.1 ∈ I₁ := by
      rcases Finset.mem_union.mp hp₁ with h | h <;> exact (Finset.mem_product.mp h).1
    have hx₂ : p.1 ∈ I₂ := by
      rcases Finset.mem_union.mp hp₂ with h | h <;> exact (Finset.mem_product.mp h).1
    exact Finset.disjoint_left.mp hdisj hx₁ hx₂
  have hd_bot : Disjoint R₁₁ R₂₁ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1
  let f (R : Finset (ℤ × ℤ)) : ℝ := ((R.filter (· ∈ S)).card : ℝ)
  have hf_union : ∀ A B : Finset (ℤ × ℤ), Disjoint A B → f (A ∪ B) = f A + f B := by
    intro A B hAB
    dsimp [f]
    have hAB' : Disjoint (A.filter (· ∈ S)) (B.filter (· ∈ S)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB
    rw [Finset.filter_union, Finset.card_union_of_disjoint hAB']
    push_cast
    rfl
  have htot : f (gridSquare b) = f R₁₁ + f R₁₂ + f R₂₁ + f R₂₂ := by
    rw [hsq_b, hf_union _ _ hd_lr, hf_union _ _ hd_left, hf_union _ _ hd_right]
    ring
  have hA : (1 - ε) * (b : ℝ) * k b ≤ f R₁₁ + f R₁₂ + f R₂₁ + f R₂₂ := by
    rw [← htot]
    dsimp [f]
    rw [← gridCount_eq_card_filter]
    exact hdens i hi1 him
  have hB : (1 - ε) * (a : ℝ) * k a ≤ f R₁₁ := by
    dsimp [f]
    rw [hR₁₁, ← gridCount_eq_card_filter]
    by_cases hi2 : 2 ≤ i
    · exact hdens (i - 1) (by omega) (by omega)
    · have hi_eq : i = 1 := by omega
      have ha0 : a = 0 := by simp [a, hi_eq]
      simp [ha0]
  have hleft_eq : R₁₁ ∪ R₁₂ = I₁ ×ˢ Finset.Icc 1 (b : ℤ) := by
    ext p
    simp only [R₁₁, R₁₂, ← hunion, Finset.mem_union, Finset.mem_product]
    tauto
  have hC : f R₁₁ + f R₁₂ ≤ (a : ℝ) * k b := by
    rw [← hf_union _ _ hd_left, hleft_eq, ← hI₁_card]
    exact card_filter_rect_vert_le hS hb1 I₁ (Finset.Icc 1 (b : ℤ)) hI₁_bounds hIb_bounds
  have hbot_eq : R₁₁ ∪ R₂₁ = Finset.Icc 1 (b : ℤ) ×ˢ I₁ := by
    ext p
    simp only [R₁₁, R₂₁, ← hunion, Finset.mem_union, Finset.mem_product]
    tauto
  have hD : f R₁₁ + f R₂₁ ≤ (a : ℝ) * k b := by
    rw [← hf_union _ _ hd_bot, hbot_eq, ← hI₁_card]
    exact card_filter_rect_horiz_le hS hb1 (Finset.Icc 1 (b : ℤ)) I₁ hIb_bounds hI₁_bounds
  have ha_cast : (a : ℝ) = ((i - 1 : ℕ) : ℝ) * (n₀ : ℝ) := by
    dsimp [a]; push_cast; rfl
  have hb_cast : (b : ℝ) = (i : ℝ) * (n₀ : ℝ) := by
    dsimp [b]; push_cast; rfl
  have hi_sub : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  have halg :
      ((((i - 1 : ℕ) : ℝ) * (1 - ε) * k a -
          (((i : ℝ) * (1 - ε) * k b) - 2 * (1 - (i : ℝ) * ε) * k b)) * (n₀ : ℝ)) =
        (1 - ε) * (b : ℝ) * k b + (1 - ε) * (a : ℝ) * k a - 2 * (a : ℝ) * k b := by
    rw [ha_cast, hb_cast, hi_sub]
    ring
  rw [← hR₂₂]
  change _ ≤ f R₂₂
  linarith

private lemma sum_diagTile_upper_bound {S : Set (ℤ × ℤ)} {k : ℕ → ℝ} [DecidablePred (· ∈ S)]
    (hS : IsNoKPlusOneInLine S k) {n₀ m : ℕ} (hn₀ : 1 ≤ n₀) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.Icc 1 m, (((diagTile n₀ i).filter (· ∈ S)).card : ℝ)) ≤
      2 * (n₀ : ℝ) * k (m * n₀) := by
  classical
  have hmn₀ : 1 ≤ m * n₀ := Nat.mul_pos hm hn₀
  have hpair :
      (Finset.Icc 1 m : Set ℕ).PairwiseDisjoint fun i ↦ (diagTile n₀ i).filter (· ∈ S) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    simp only [diagTile, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : i * n₀ ≤ (j - 1) * n₀ := Nat.mul_le_mul_right n₀ (by omega)
      have hle' : ((i * n₀ : ℕ) : ℤ) ≤ (((j - 1) * n₀ : ℕ) : ℤ) := Int.ofNat_le.mpr hle
      omega
    · have hle : j * n₀ ≤ (i - 1) * n₀ := Nat.mul_le_mul_right n₀ (by omega)
      have hle' : ((j * n₀ : ℕ) : ℤ) ≤ (((i - 1) * n₀ : ℕ) : ℤ) := Int.ofNat_le.mpr hle
      omega
  let D : Finset ℤ := Finset.Icc (-((n₀ : ℤ) - 1)) ((n₀ : ℤ) - 1)
  let diagLineFn (d : ℤ) : Finset (ℤ × ℤ) :=
    (gridSquare (m * n₀)).filter fun p ↦ p ∈ S ∧ toRealPlane p ∈ slopeInterceptLine 1 (d : ℝ)
  have hcover : (Finset.Icc 1 m).biUnion (fun i ↦ (diagTile n₀ i).filter (· ∈ S)) ⊆
      D.biUnion diagLineFn := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    simp only [Finset.mem_Icc] at hi
    simp only [diagTile, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpi
    rcases hpi with ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hpS⟩
    have h0 : (0 : ℤ) ≤ (((i - 1) * n₀ : ℕ) : ℤ) := Nat.cast_nonneg _
    have him : ((i * n₀ : ℕ) : ℤ) ≤ ((m * n₀ : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right n₀ hi.2)
    have hdiff_eq : ((i * n₀ : ℕ) : ℤ) - (((i - 1) * n₀ : ℕ) : ℤ) = (n₀ : ℤ) := by
      have hnat : (i - 1) * n₀ + n₀ = i * n₀ := by
        calc
          (i - 1) * n₀ + n₀ = ((i - 1) + 1) * n₀ := by ring
          _ = i * n₀ := by rw [Nat.sub_add_cancel hi.1]
      omega
    refine Finset.mem_biUnion.mpr ⟨p.2 - p.1, ?_, ?_⟩
    · simp only [D, Finset.mem_Icc]
      omega
    · simp only [diagLineFn, Finset.mem_filter, mem_gridSquare, mem_slopeInterceptLine,
        toRealPlane_fst, toRealPlane_snd, one_mul]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, hpS, ?_⟩
      push_cast
      ring
  have hsum_card :
      ∑ i ∈ Finset.Icc 1 m, ((diagTile n₀ i).filter (· ∈ S)).card =
        ((Finset.Icc 1 m).biUnion (fun i ↦ (diagTile n₀ i).filter (· ∈ S))).card :=
    (Finset.card_biUnion hpair).symm
  have hcard_le :
      (∑ i ∈ Finset.Icc 1 m, (((diagTile n₀ i).filter (· ∈ S)).card : ℝ)) ≤
        ∑ d ∈ D, ((diagLineFn d).card : ℝ) := by
    exact_mod_cast (hsum_card.le.trans (Finset.card_le_card hcover)).trans Finset.card_biUnion_le
  refine hcard_le.trans ?_
  have hD_card : D.card = 2 * n₀ - 1 := by
    dsimp [D]
    rw [Int.card_Icc]
    omega
  have hk_nonneg : 0 ≤ k (m * n₀) := hS.nonneg hmn₀
  calc
    ∑ d ∈ D, ((diagLineFn d).card : ℝ) ≤ ∑ _d ∈ D, k (m * n₀) := by
      refine Finset.sum_le_sum fun d _ ↦ ?_
      change (((gridSquare (m * n₀)).filter fun p ↦ p ∈ S ∧
        toRealPlane p ∈ slopeInterceptLine 1 (d : ℝ)).card : ℝ) ≤ k (m * n₀)
      rw [← lineGridCount_eq_card_filter]
      exact isNoKPlusOneInLine_iff.mp hS (m * n₀) hmn₀ (slopeInterceptLine 1 (d : ℝ))
        (isPlaneLine_slopeInterceptLine 1 (d : ℝ))
    _ = (D.card : ℝ) * k (m * n₀) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (n₀ : ℝ) * k (m * n₀) := by
      have hle_card : (D.card : ℝ) ≤ 2 * (n₀ : ℝ) := by
        rw [hD_card]
        have h1 : 1 ≤ 2 * n₀ := by omega
        rw [Nat.cast_sub h1]
        push_cast
        linarith
      exact mul_le_mul_of_nonneg_right hle_card hk_nonneg

/-- Diagonal-tiling inequality: if $|S \cap [1, i n_0]^2| \ge (1 - \varepsilon) i n_0 k(i n_0)$
holds for every $1 \le i \le m$, then partitioning the main-diagonal $n_0 \times n_0$ blocks of
$[1, m n_0]^2$ along slope-$1$ lines yields
$$\sum_{i=1}^{m-1} 2 (1 - i \varepsilon) k(i n_0) \le m (1 + \varepsilon) k(m n_0).$$ -/
theorem diagonal_tiling_sum_bound {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) {n₀ m : ℕ} (hn₀ : 1 ≤ n₀) (hm : 1 ≤ m) {ε : ℝ}
    (hdens : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      (1 - ε) * ((i * n₀ : ℕ) : ℝ) * k (i * n₀) ≤ (gridCount S (i * n₀) : ℝ)) :
    ∑ i ∈ Finset.Icc 1 (m - 1), 2 * (1 - (i : ℝ) * ε) * k (i * n₀) ≤
      (m : ℝ) * (1 + ε) * k (m * n₀) := by
  classical
  let u (i : ℕ) : ℝ := (i : ℝ) * (1 - ε) * k (i * n₀)
  let w (i : ℕ) : ℝ := 2 * (1 - (i : ℝ) * ε) * k (i * n₀)
  have hsum_low :
      (∑ i ∈ Finset.Icc 1 m, (u (i - 1) - (u i - w i)) * (n₀ : ℝ)) ≤
        ∑ i ∈ Finset.Icc 1 m, (((diagTile n₀ i).filter (· ∈ S)).card : ℝ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    exact diagTile_lower_bound hS hn₀ hi1 him hdens
  have hsum_high := sum_diagTile_upper_bound hS hn₀ hm
  have hcomb :
      (∑ i ∈ Finset.Icc 1 m, (u (i - 1) - (u i - w i))) * (n₀ : ℝ) ≤
        2 * (n₀ : ℝ) * k (m * n₀) := by
    rw [Finset.sum_mul]
    exact hsum_low.trans hsum_high
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
  have hdiv : (∑ i ∈ Finset.Icc 1 m, (u (i - 1) - (u i - w i))) ≤ 2 * k (m * n₀) := by
    nlinarith
  have htel :
      (∑ i ∈ Finset.Icc 1 m, (u (i - 1) - u i)) = u 0 - u m := by
    have hIco : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
    rw [hIco]
    have hshift :
        (∑ i ∈ Finset.Ico 1 (m + 1), (u (i - 1) - u i)) =
          ∑ j ∈ Finset.range m, (u j - u (j + 1)) := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        simp only [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have hi' : i - 1 + 1 = i := by omega
        rw [hi']
    rw [hshift, Finset.sum_range_sub']
  have hsplit_sum :
      (∑ i ∈ Finset.Icc 1 m, (u (i - 1) - (u i - w i))) =
        (u 0 - u m) + ∑ i ∈ Finset.Icc 1 m, w i := by
    have heq : ∀ i, u (i - 1) - (u i - w i) = (u (i - 1) - u i) + w i := fun _ ↦ by ring
    simp_rw [heq, Finset.sum_add_distrib, htel]
  have hw_split :
      (∑ i ∈ Finset.Icc 1 m, w i) = (∑ i ∈ Finset.Icc 1 (m - 1), w i) + w m := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_eq]
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [← hm_eq]
  have hu0 : u 0 = 0 := by simp [u]
  rw [hsplit_sum, hw_split, hu0] at hdiv
  dsimp [u, w] at hdiv ⊢
  linarith

/-! ### Multiplicative Step to Polynomial Growth (`IsBigO`) -/

private lemma isBigO_rpow_of_mul_step {k : ℕ → ℝ} (hmono : MonotoneOnPosNat k)
    (hpos : PosOnPosNat k) {b n₀ : ℕ} (hb : 2 ≤ b) (hn₀ : 1 ≤ n₀) {r : ℝ} (hr : 1 < r)
    (hstep : ∀ N : ℕ, n₀ ≤ N → r * k N ≤ k (b * N)) :
    (fun n : ℕ ↦ (n : ℝ) ^ (Real.log r / Real.log (b : ℝ))) =O[Filter.atTop] k := by
  have hmono' := monotoneOnPosNat_iff.mp hmono
  have hpos' := posOnPosNat_iff.mp hpos
  let c : ℝ := Real.log r / Real.log (b : ℝ)
  have hb_real : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_real
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hc_pos : 0 < c := div_pos hlogr_pos hlogb_pos
  have hr_pos : 0 < r := by linarith
  have hpow : ∀ a : ℕ, r ^ a * k n₀ ≤ k (b ^ a * n₀) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have hba1 : 1 ≤ b ^ a := Nat.one_le_pow a b (by omega)
      have hN : n₀ ≤ b ^ a * n₀ := Nat.le_mul_of_pos_left n₀ hba1
      have hst := hstep (b ^ a * n₀) hN
      have hmul : b * (b ^ a * n₀) = b ^ (a + 1) * n₀ := by ring
      rw [hmul] at hst
      calc
        r ^ (a + 1) * k n₀ = r * (r ^ a * k n₀) := by ring
        _ ≤ r * k (b ^ a * n₀) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ ≤ k (b ^ (a + 1) * n₀) := hst
  have hkn₀_pos : 0 < k n₀ := hpos' hn₀
  have hbn₀_pos : (0 : ℝ) < ((b * n₀ : ℕ) : ℝ) := by
    have : 1 ≤ b * n₀ := Nat.mul_pos (by omega) hn₀
    exact_mod_cast this
  refine Asymptotics.isBigO_iff.mpr ⟨((b * n₀ : ℕ) : ℝ) ^ c / k n₀, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  let a : ℕ := Nat.log b (n / n₀)
  have hdiv_ne : n / n₀ ≠ 0 := by
    have : 1 ≤ n / n₀ := Nat.div_pos hn (by omega)
    omega
  have hlow_div : b ^ a ≤ n / n₀ := Nat.pow_log_le_self b hdiv_ne
  have hlow : b ^ a * n₀ ≤ n :=
    (Nat.mul_le_mul_right n₀ hlow_div).trans (Nat.div_mul_le_self n n₀)
  have hba1 : 1 ≤ b ^ a * n₀ := Nat.mul_pos (Nat.one_le_pow a b (by omega)) hn₀
  have hk_low : k (b ^ a * n₀) ≤ k n := hmono' hba1 hlow
  have hhigh_div : n / n₀ < b ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < b) (n / n₀)
  have hhigh_nat : n ≤ (b * n₀) * b ^ a := by
    have h1 : n < (n / n₀ + 1) * n₀ := by
      have hmod := Nat.div_add_mod n n₀
      have hlt := Nat.mod_lt n (by omega : 0 < n₀)
      nlinarith
    have h2 : (n / n₀ + 1) * n₀ ≤ b ^ (a + 1) * n₀ :=
      Nat.mul_le_mul_right n₀ (by omega : n / n₀ + 1 ≤ b ^ (a + 1))
    have h3 : b ^ (a + 1) * n₀ = (b * n₀) * b ^ a := by ring
    omega
  have hratio_le : (n : ℝ) / ((b * n₀ : ℕ) : ℝ) ≤ ((b : ℝ) ^ a) := by
    rw [div_le_iff₀ hbn₀_pos]
    calc
      (n : ℝ) ≤ (((b * n₀) * b ^ a : ℕ) : ℝ) := by exact_mod_cast hhigh_nat
      _ = ((b : ℝ) ^ a) * ((b * n₀ : ℕ) : ℝ) := by push_cast; ring
  have hba_rpow : (((b : ℝ) ^ a) ^ c) = r ^ a := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
    rw [Real.rpow_def_of_pos (pow_pos hb_pos a), Real.log_pow]
    have hexp : (a : ℝ) * Real.log (b : ℝ) * c = (a : ℝ) * Real.log r := by
      dsimp [c]
      field_simp [hlogb_pos.ne']
    rw [hexp, Real.exp_nat_mul, Real.exp_log hr_pos]
  have hrpow_le : ((n : ℝ) / ((b * n₀ : ℕ) : ℝ)) ^ c ≤ r ^ a := by
    rw [← hba_rpow]
    exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg n) hbn₀_pos.le) hratio_le hc_pos.le
  have hdiv_rpow :
      ((n : ℝ) / ((b * n₀ : ℕ) : ℝ)) ^ c = (n : ℝ) ^ c / (((b * n₀ : ℕ) : ℝ) ^ c) :=
    Real.div_rpow (Nat.cast_nonneg n) hbn₀_pos.le c
  rw [hdiv_rpow, div_le_iff₀ (Real.rpow_pos_of_pos hbn₀_pos c)] at hrpow_le
  have hmain : (n : ℝ) ^ c ≤ (((b * n₀ : ℕ) : ℝ) ^ c / k n₀) * k n := by
    have hmul := mul_le_mul_of_nonneg_right hrpow_le hkn₀_pos.le
    have hkn : r ^ a * k n₀ ≤ k n := (hpow a).trans hk_low
    have hbn_pos : 0 < ((b * n₀ : ℕ) : ℝ) ^ c := Real.rpow_pos_of_pos hbn₀_pos c
    rw [div_mul_eq_mul_div, le_div_iff₀ hkn₀_pos]
    calc
      (n : ℝ) ^ c * k n₀ ≤ (r ^ a * ((b * n₀ : ℕ) : ℝ) ^ c) * k n₀ := hmul
      _ = ((b * n₀ : ℕ) : ℝ) ^ c * (r ^ a * k n₀) := by ring
      _ ≤ ((b * n₀ : ℕ) : ℝ) ^ c * k n := mul_le_mul_of_nonneg_left hkn hbn_pos.le
  have hn1 : 1 ≤ n := hn₀.trans hn
  have hnc_nonneg : 0 ≤ (n : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg n) c
  have hkn_nonneg : 0 ≤ k n := (hpos' hn1).le
  rw [Real.norm_of_nonneg hnc_nonneg, Real.norm_of_nonneg hkn_nonneg]
  exact hmain

/-! ### Polynomial Growth at Density $\ge 0.897$ and Density $1$ -/

/-- Uniform growth-rate criterion for density $\ge 0.897$: there exists an absolute constant
$c > 0$ such that every monotone positive limiter $k$ admitting a no-$(k(n)+1)$-in-line set $S$
with asymptotic density at least $0.897$ satisfies $n^c = O(k(n))$, i.e. $k(n) = \Omega(n^c)$. -/
theorem exists_omega_pow_of_density_ge_897 :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ → ℝ) (S : Set (ℤ × ℤ)),
      MonotoneOnPosNat k → PosOnPosNat k → IsNoKPlusOneInLine S k →
      ((897 / 1000 : ℝ) : EReal) ≤ pointSetDensity S k →
      (fun n : ℕ ↦ (n : ℝ) ^ c) =O[Filter.atTop] k := by
  let r : ℝ := 10005 / 10000
  have hr : 1 < r := by norm_num [r]
  have hc_pos : 0 < Real.log r / Real.log (5 : ℝ) :=
    div_pos (Real.log_pos hr) (Real.log_pos (by norm_num))
  refine ⟨Real.log r / Real.log (5 : ℝ), hc_pos, ?_⟩
  intro k S hmono hpos hS hdens
  have hpos' := posOnPosNat_iff.mp hpos
  let ε : ℝ := 1036 / 10000
  have hε_lt : 1 - ε < 897 / 1000 := by norm_num [ε]
  have hev := (coe_le_pointSetDensity_iff.mp hdens) (1 - ε) hε_lt
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  let n₀ : ℕ := max N₁ 1
  have hn₀1 : 1 ≤ n₀ := le_max_right N₁ 1
  have hgrid : ∀ n : ℕ, n₀ ≤ n → (1 - ε) * (n : ℝ) * k n ≤ (gridCount S n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := hn₀1.trans hn
    have hkn_pos : 0 < k n * (n : ℝ) := mul_pos (hpos' hn1) (by positivity)
    have hdiv := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [le_div_iff₀ hkn_pos] at hdiv
    linarith
  refine isBigO_rpow_of_mul_step hmono hpos (by norm_num : 2 ≤ 5) hn₀1 hr ?_
  intro N hN
  have hN1 : 1 ≤ N := hn₀1.trans hN
  have hdens_N : ∀ m : ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ m →
      (1 - ε) * ((i * N : ℕ) : ℝ) * k (i * N) ≤ (gridCount S (i * N) : ℝ) := by
    intro m i hi1 _
    exact hgrid (i * N) (hN.trans (Nat.le_mul_of_pos_left N hi1))
  have hm2 := diagonal_tiling_sum_bound hS hN1 (by norm_num : 1 ≤ 2) (hdens_N 2)
  have hm3 := diagonal_tiling_sum_bound hS hN1 (by norm_num : 1 ≤ 3) (hdens_N 3)
  have hm4 := diagonal_tiling_sum_bound hS hN1 (by norm_num : 1 ≤ 4) (hdens_N 4)
  have hm5 := diagonal_tiling_sum_bound hS hN1 (by norm_num : 1 ≤ 5) (hdens_N 5)
  have hIcc2 : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
  have hIcc3 : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  have hIcc4 : Finset.Icc 1 (4 - 1) = ({1, 2, 3} : Finset ℕ) := by decide
  have hIcc5 : Finset.Icc 1 (5 - 1) = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hIcc2] at hm2
  rw [hIcc3] at hm3
  rw [hIcc4] at hm4
  rw [hIcc5] at hm5
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, one_mul] at hm2 hm3 hm4 hm5
  norm_num [ε] at hm2 hm3 hm4 hm5
  have hkN_pos : 0 < k N := hpos' hN1
  dsimp [r]
  linarith

/-- Any monotone positive limiter $k$ admitting a no-$(k(n)+1)$-in-line set $S$ with asymptotic
density at least $0.897$ grows at least polynomially: $k(n) = \Omega(n^c)$ for some constant
$c > 0$. -/
theorem omega_pow_of_density_ge_897 {k : ℕ → ℝ} {S : Set (ℤ × ℤ)}
    (hmono : MonotoneOnPosNat k) (hpos : PosOnPosNat k) (hS : IsNoKPlusOneInLine S k)
    (hdens : ((897 / 1000 : ℝ) : EReal) ≤ pointSetDensity S k) :
    ∃ c : ℝ, 0 < c ∧ (fun n : ℕ ↦ (n : ℝ) ^ c) =O[Filter.atTop] k := by
  obtain ⟨c, hc, hall⟩ := exists_omega_pow_of_density_ge_897
  exact ⟨c, hc, hall k S hmono hpos hS hdens⟩

/-- For any positive constant limiter $k(n) = K > 0$, every extensible no-$(K+1)$-in-line set $S$
has asymptotic density strictly below $0.897$. -/
theorem pointSetDensity_lt_897_of_const {S : Set (ℤ × ℤ)} {K : ℝ} (hK : 0 < K)
    (hS : IsNoKPlusOneInLine S (fun _ ↦ K)) :
    pointSetDensity S (fun _ ↦ K) < ((897 / 1000 : ℝ) : EReal) := by
  by_contra hnot
  push Not at hnot
  have hmono : MonotoneOnPosNat (fun _ : ℕ ↦ K) :=
    monotoneOnPosNat_iff.mpr fun _ _ _ _ ↦ le_rfl
  have hpos : PosOnPosNat (fun _ : ℕ ↦ K) :=
    posOnPosNat_iff.mpr fun _ _ ↦ hK
  obtain ⟨c, hc, hbigO⟩ := omega_pow_of_density_ge_897 hmono hpos hS hnot
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbigO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  let B : ℝ := max (C * K) 1 + 1
  have hB_pos : 0 < B := by positivity
  let M : ℕ := ⌈Real.exp (Real.log B / c)⌉₊ + 1
  let n : ℕ := max (max N M) 1
  have hbound := hN n ((le_max_left N M).trans (le_max_left _ 1))
  have hn_ge_M : M ≤ n := (le_max_right N M).trans (le_max_left _ 1)
  have hn_gt_exp : Real.exp (Real.log B / c) < (n : ℝ) := by
    calc
      Real.exp (Real.log B / c) ≤ (⌈Real.exp (Real.log B / c)⌉₊ : ℝ) := Nat.le_ceil _
      _ < (M : ℝ) := by dsimp [M]; push_cast; linarith
      _ ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge_M
  have hgt : B < (n : ℝ) ^ c := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) hn_gt_exp
    have hlog := Real.log_lt_log (Real.exp_pos _) hn_gt_exp
    rw [Real.log_exp, div_lt_iff₀ hc] at hlog
    rw [← Real.exp_log hB_pos, Real.rpow_def_of_pos hn_pos]
    exact Real.exp_lt_exp.mpr hlog
  have hnc_nonneg : 0 ≤ (n : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg n) c
  rw [Real.norm_of_nonneg hnc_nonneg, Real.norm_of_nonneg hK.le] at hbound
  have hCK : C * K < B := by
    dsimp [B]
    linarith [le_max_left (C * K) 1]
  linarith

/-- Upper bound for Erde's extensible no-three-in-line problem: every set $S \subseteq \mathbb{Z}^2$
in general position satisfies $\liminf_{n \to \infty} |S \cap [1, n]^2| / (2 n) < 0.897$. -/
theorem NoThreeInLine.pointSetDensity_lt_897 {S : Set (ℤ × ℤ)} (hS : NoThreeInLine S) :
    pointSetDensity S (fun _ ↦ 2) < ((897 / 1000 : ℝ) : EReal) :=
  pointSetDensity_lt_897_of_const (by norm_num) hS.isNoKPlusOneInLine_two

private noncomputable def recFactor : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | r + 2, ε =>
      (∑ i ∈ (Finset.Icc 1 (r + 1)).attach,
        2 * (1 - ((i : ℕ) : ℝ) * ε) *
          have : (i : ℕ) < r + 2 := by
            have := (Finset.mem_Icc.mp i.2).2
            omega
          recFactor (i : ℕ) ε) /
        (((r + 2 : ℕ) : ℝ) * (1 + ε))
termination_by r _ => r

private lemma recFactor_succ_succ (r : ℕ) (ε : ℝ) :
    recFactor (r + 2) ε =
      (∑ i ∈ Finset.Icc 1 (r + 1), 2 * (1 - (i : ℝ) * ε) * recFactor i ε) /
        (((r + 2 : ℕ) : ℝ) * (1 + ε)) := by
  conv_lhs => rw [recFactor]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (r + 1)) fun i ↦ 2 * (1 - (i : ℝ) * ε) * recFactor i ε

private lemma recFactor_zero_at_zero : ∀ r : ℕ, 2 ≤ r → recFactor r 0 = ((r : ℝ) + 1) / 3 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 := recFactor_succ_succ 0 0
    have hIcc : Finset.Icc 1 (0 + 1) = ({1} : Finset ℕ) := by decide
    have hr1 : recFactor 1 0 = 1 := by simp [recFactor]
    rw [hIcc, Finset.sum_singleton, hr1] at h2
    norm_num at h2
    rw [h2]
    norm_num
  | succ d hd ih =>
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = t + 2 := ⟨d - 2, by omega⟩
    have hnext := recFactor_succ_succ (t + 1) 0
    have hprev := recFactor_succ_succ t 0
    simp only [mul_zero, sub_zero, add_zero, mul_one] at hnext hprev
    have hsum_prev :
        (∑ i ∈ Finset.Icc 1 (t + 1), 2 * recFactor i 0) =
          ((t + 2 : ℕ) : ℝ) * recFactor (t + 2) 0 := by
      have hpos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
      rw [hprev]
      field_simp [hpos.ne']
    rw [show t + 2 + 1 = t + 1 + 2 by omega, hnext,
      show t + 1 + 1 = t + 2 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 2), hsum_prev, ih]
    have hpos3 : (0 : ℝ) < ((t + 1 + 2 : ℕ) : ℝ) := by positivity
    push_cast
    field_simp [hpos3.ne']
    ring

private lemma continuousAt_recFactor_zero : ∀ r : ℕ, ContinuousAt (recFactor r) 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 =>
      have h0 : recFactor 0 = fun _ : ℝ ↦ (0 : ℝ) := by ext; simp [recFactor]
      rw [h0]
      exact continuousAt_const
    | 1 =>
      have h1 : recFactor 1 = fun _ : ℝ ↦ (1 : ℝ) := by ext; simp [recFactor]
      rw [h1]
      exact continuousAt_const
    | t + 2 =>
      have hfun : recFactor (t + 2) = fun ε : ℝ ↦
          (∑ i ∈ Finset.Icc 1 (t + 1), 2 * (1 - (i : ℝ) * ε) * recFactor i ε) /
            (((t + 2 : ℕ) : ℝ) * (1 + ε)) := by
        ext ε
        exact recFactor_succ_succ t ε
      rw [hfun]
      have hnum : ContinuousAt
          (fun ε : ℝ ↦ ∑ i ∈ Finset.Icc 1 (t + 1), 2 * (1 - (i : ℝ) * ε) * recFactor i ε) 0 := by
        refine tendsto_finsetSum _ fun i hi ↦ ?_
        have hilt : i < t + 2 := by
          have := (Finset.mem_Icc.mp hi).2
          omega
        have hc1 : ContinuousAt (fun ε : ℝ ↦ 2 * (1 - (i : ℝ) * ε)) 0 := by fun_prop
        exact hc1.mul (ih i hilt)
      have hden : ContinuousAt (fun ε : ℝ ↦ ((t + 2 : ℕ) : ℝ) * (1 + ε)) 0 := by fun_prop
      have hden0 : ((t + 2 : ℕ) : ℝ) * (1 + (0 : ℝ)) ≠ 0 := by positivity
      exact hnum.div hden hden0

/-- Growth-rate criterion at optimal density $1$: if a monotone positive limiter $k$ admits an
extensible no-$(k(n)+1)$-in-line set $S$ with asymptotic density $1$, then $k(n) = \Omega(n^c)$ for
every exponent $c < 1$. -/
theorem omega_pow_of_density_eq_one {k : ℕ → ℝ} {S : Set (ℤ × ℤ)}
    (hmono : MonotoneOnPosNat k) (hpos : PosOnPosNat k) (hS : IsNoKPlusOneInLine S k)
    (hdens : pointSetDensity S k = 1) {c : ℝ} (hc : c < 1) :
    (fun n : ℕ ↦ (n : ℝ) ^ c) =O[Filter.atTop] k := by
  have hpos' := posOnPosNat_iff.mp hpos
  let c₁ : ℝ := max c (1 / 2)
  have hc₁_lt : c₁ < 1 := max_lt hc (by norm_num)
  have h1c₁_pos : 0 < 1 - c₁ := by linarith
  let m : ℕ := max 4 (⌊Real.exp (Real.log 3 / (1 - c₁))⌋₊ + 1)
  have hm4 : 4 ≤ m := le_max_left 4 _
  have hm_gt_exp : Real.exp (Real.log 3 / (1 - c₁)) < (m : ℝ) := by
    have hlt : Real.exp (Real.log 3 / (1 - c₁)) <
        ((⌊Real.exp (Real.log 3 / (1 - c₁))⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    exact hlt.trans_le (Nat.cast_le.mpr (le_max_right 4 _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have hlog_ineq : Real.log 3 / (1 - c₁) < Real.log (m : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hm_gt_exp
    simpa [Real.log_exp] using this
  have hexp_gt : c₁ < Real.log ((m : ℝ) / 3) / Real.log (m : ℝ) := by
    rw [Real.log_div hm_pos.ne' (by norm_num)]
    have hdiv : Real.log 3 / Real.log (m : ℝ) < 1 - c₁ := by
      rw [div_lt_iff₀ hlogm_pos]
      rw [div_lt_iff₀ h1c₁_pos] at hlog_ineq
      linarith
    have hsplit :
        (Real.log (m : ℝ) - Real.log 3) / Real.log (m : ℝ) =
          1 - Real.log 3 / Real.log (m : ℝ) := by
      field_simp [hlogm_pos.ne']
    rw [hsplit]
    linarith
  have hrec0 : recFactor m 0 = ((m : ℝ) + 1) / 3 := recFactor_zero_at_zero m (by omega)
  have hcont := Metric.continuousAt_iff.mp (continuousAt_recFactor_zero m) (1 / 3) (by norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont
  let ε : ℝ := min (δ / 2) (1 / (2 * (m : ℝ)))
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hε_lt_inv : ε < 1 / (m : ℝ) := by
    have : 1 / (2 * (m : ℝ)) < 1 / (m : ℝ) :=
      one_div_lt_one_div_of_lt hm_pos (by linarith)
    exact (min_le_right _ _).trans_lt this
  have hrec_ε : (m : ℝ) / 3 ≤ recFactor m ε := by
    have hdist_in : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact hε_lt_δ
    have hdist := hδ hdist_in
    rw [Real.dist_eq, hrec0, abs_lt] at hdist
    linarith
  have hdens_ge : ((1 : ℝ) : EReal) ≤ pointSetDensity S k := by
    rw [hdens]
    rfl
  have hev := (coe_le_pointSetDensity_iff.mp hdens_ge) (1 - ε) (by linarith)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  let n₀ : ℕ := max N₁ 1
  have hn₀1 : 1 ≤ n₀ := le_max_right N₁ 1
  have hgrid : ∀ n : ℕ, n₀ ≤ n → (1 - ε) * (n : ℝ) * k n ≤ (gridCount S n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := hn₀1.trans hn
    have hkn_pos : 0 < k n * (n : ℝ) := mul_pos (hpos' hn1) (by positivity)
    have hdiv := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [le_div_iff₀ hkn_pos] at hdiv
    linarith
  have hstep : ∀ N : ℕ, n₀ ≤ N → ((m : ℝ) / 3) * k N ≤ k (m * N) := by
    intro N hN
    have hN1 : 1 ≤ N := hn₀1.trans hN
    have hrec_bound : ∀ r : ℕ, 1 ≤ r → r ≤ m → recFactor r ε * k N ≤ k (r * N) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr1 hrm
        match r with
        | 0 => omega
        | 1 => simp [recFactor]
        | t + 2 =>
          have hsum_le :
              (∑ i ∈ Finset.Icc 1 (t + 1), 2 * (1 - (i : ℝ) * ε) * recFactor i ε) * k N ≤
                ∑ i ∈ Finset.Icc 1 (t + 1), 2 * (1 - (i : ℝ) * ε) * k (i * N) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
            have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i ≤ m)
            have hiε : (i : ℝ) * ε ≤ 1 := by
              have h1 : (i : ℝ) * ε ≤ (m : ℝ) * ε := mul_le_mul_of_nonneg_right him hε_pos.le
              have h2 : (m : ℝ) * ε < 1 := (lt_div_iff₀' hm_pos).mp hε_lt_inv
              linarith
            have hcoeff : 0 ≤ 2 * (1 - (i : ℝ) * ε) := by linarith
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (ih i (by omega) hi1 (by omega)) hcoeff
          have hdiag := diagonal_tiling_sum_bound hS hN1 (by omega : 1 ≤ t + 2)
            (fun i hi1 _ ↦ hgrid (i * N) (hN.trans (Nat.le_mul_of_pos_left N hi1)))
          have hcomb := hsum_le.trans hdiag
          have hden_pos : 0 < ((t + 2 : ℕ) : ℝ) * (1 + ε) :=
            mul_pos (by positivity) (by linarith)
          rw [recFactor_succ_succ, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
          linarith
    have hkN_nonneg : 0 ≤ k N := (hpos' hN1).le
    exact (mul_le_mul_of_nonneg_right hrec_ε hkN_nonneg).trans (hrec_bound m (by omega) le_rfl)
  have hr_gt1 : 1 < (m : ℝ) / 3 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    linarith
  have hbigO₂ := isBigO_rpow_of_mul_step hmono hpos (by omega : 2 ≤ m) hn₀1 hr_gt1 hstep
  have hc_le : c ≤ Real.log ((m : ℝ) / 3) / Real.log (m : ℝ) :=
    (le_max_left c (1 / 2)).trans hexp_gt.le
  have hdom :
      (fun n : ℕ ↦ (n : ℝ) ^ c) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (Real.log ((m : ℝ) / 3) / Real.log (m : ℝ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hc_le
  exact hdom.trans hbigO₂

/-! ### Step-Size and Consecutive-Ratio Density Upper Bounds -/

private lemma gridCount_add_le {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (gridCount S (n + d) : ℝ) ≤ (n : ℝ) * k n + 2 * (d : ℝ) * k (n + d) := by
  classical
  have hnd1 : 1 ≤ n + d := by omega
  let A : Finset (ℤ × ℤ) := (gridSquare n).filter (· ∈ S)
  let I_hi : Finset ℤ := Finset.Icc ((n : ℤ) + 1) ((n + d : ℕ) : ℤ)
  let I_all : Finset ℤ := Finset.Icc 1 ((n + d : ℕ) : ℤ)
  let B : Finset (ℤ × ℤ) := (I_hi ×ˢ I_all).filter (· ∈ S)
  let C : Finset (ℤ × ℤ) := (I_all ×ˢ I_hi).filter (· ∈ S)
  have hsub : (gridSquare (n + d)).filter (· ∈ S) ⊆ (A ∪ B) ∪ C := by
    intro p hp
    simp only [Finset.mem_filter, mem_gridSquare] at hp
    rcases hp with ⟨⟨hx1, hx2, hy1, hy2⟩, hpS⟩
    simp only [A, B, C, I_hi, I_all, Finset.mem_union, Finset.mem_filter, mem_gridSquare,
      Finset.mem_product, Finset.mem_Icc]
    by_cases hxn : p.1 ≤ (n : ℤ)
    · by_cases hyn : p.2 ≤ (n : ℤ)
      · exact Or.inl (Or.inl ⟨⟨hx1, hxn, hy1, hyn⟩, hpS⟩)
      · exact Or.inr ⟨⟨⟨hx1, hx2⟩, ⟨by omega, hy2⟩⟩, hpS⟩
    · exact Or.inl (Or.inr ⟨⟨⟨by omega, hx2⟩, ⟨hy1, hy2⟩⟩, hpS⟩)
  have hcard_nat :
      gridCount S (n + d) ≤ A.card + B.card + C.card := by
    rw [gridCount_eq_card_filter]
    calc
      ((gridSquare (n + d)).filter (· ∈ S)).card ≤ ((A ∪ B) ∪ C).card := Finset.card_le_card hsub
      _ ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
      _ ≤ A.card + B.card + C.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hcard_real :
      (gridCount S (n + d) : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hA : (A.card : ℝ) ≤ (n : ℝ) * k n := by
    dsimp [A]
    rw [← gridCount_eq_card_filter]
    exact gridCount_le_mul_of_isNoKPlusOneInLine hS hn
  have hI_hi_bounds : ∀ x ∈ I_hi, 1 ≤ x ∧ x ≤ ((n + d : ℕ) : ℤ) := by
    intro x hx
    simp only [I_hi, Finset.mem_Icc] at hx
    exact ⟨by omega, hx.2⟩
  have hI_all_bounds : ∀ x ∈ I_all, 1 ≤ x ∧ x ≤ ((n + d : ℕ) : ℤ) := by
    intro x hx
    exact Finset.mem_Icc.mp hx
  have hI_hi_card : I_hi.card = d := by
    dsimp [I_hi]
    rw [Int.card_Icc]
    omega
  have hB : (B.card : ℝ) ≤ (d : ℝ) * k (n + d) := by
    have h := card_filter_rect_vert_le hS hnd1 I_hi I_all hI_hi_bounds hI_all_bounds
    rw [hI_hi_card] at h
    exact h
  have hC : (C.card : ℝ) ≤ (d : ℝ) * k (n + d) := by
    have h := card_filter_rect_horiz_le hS hnd1 I_all I_hi hI_all_bounds hI_hi_bounds
    rw [hI_hi_card] at h
    exact h
  linarith

private lemma liminf_le_liminf_comp (u : ℕ → EReal) {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    Filter.liminf u Filter.atTop ≤ Filter.liminf (fun n ↦ u (φ n)) Filter.atTop := by
  rw [le_liminf_iff]
  intro c hc
  exact hφ.eventually (eventually_lt_of_lt_liminf hc)

private lemma frequently_lt_of_liminf_lt_ereal {u : ℕ → EReal} {b : EReal}
    (h : Filter.liminf u Filter.atTop < b) :
    ∃ᶠ n : ℕ in Filter.atTop, u n < b := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hle : b ≤ Filter.liminf u Filter.atTop := by
    rw [le_liminf_iff]
    intro c hc
    exact hnot.mono fun n hn ↦ hc.trans_le (not_lt.mp hn)
  exact not_le_of_gt h hle

private lemma ereal_le_of_forall_pos_le_add {x : EReal} {v : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((v + ε : ℝ) : EReal)) :
    x ≤ (v : EReal) := by
  induction x with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 one_pos
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
  | coe u =>
    rw [EReal.coe_le_coe_iff]
    by_contra hgt
    push Not at hgt
    have hhalf := EReal.coe_le_coe_iff.mp (h ((u - v) / 2) (by linarith))
    linarith

/-- Step-size asymptotic density upper bound: for every extensible no-$(k(n)+1)$-in-line set $S$
with $k(n) > 0$ eventually and every step function $f : \mathbb{N} \to \mathbb{N}$,
$$\liminf_{n \to \infty} \frac{|S \cap [1, n]^2|}{n k(n)} \le
  \liminf_{n \to \infty} \left(\frac{k(n)}{(1 + f(n) / n) k(n + f(n))} +
    \frac{2 f(n)}{n + f(n)}\right).$$ -/
theorem pointSetDensity_le_liminf_step {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) (hk : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n) (f : ℕ → ℕ) :
    pointSetDensity S k ≤
      Filter.liminf
        (fun n : ℕ ↦
          (((k n / ((1 + (f n : ℝ) / (n : ℝ)) * k (n + f n)) +
              2 * (f n : ℝ) / ((n + f n : ℕ) : ℝ)) : ℝ) : EReal))
        Filter.atTop := by
  rw [pointSetDensity_def]
  have hφ : Filter.Tendsto (fun n : ℕ ↦ n + f n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.le_add_right n (f n)) Filter.tendsto_id
  refine (liminf_le_liminf_comp _ hφ).trans ?_
  refine Filter.liminf_le_liminf ?_
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hk
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
  rw [EReal.coe_le_coe_iff]
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnf_pos : (0 : ℝ) < ((n + f n : ℕ) : ℝ) := by
    have : 1 ≤ n + f n := by omega
    exact_mod_cast this
  have hknf_pos : 0 < k (n + f n) :=
    hN₀ (n + f n) (((le_max_left N₀ 1).trans hn).trans (Nat.le_add_right n (f n)))
  have hstep := gridCount_add_le hS hn1 (f n)
  have hden_pos : 0 < k (n + f n) * ((n + f n : ℕ) : ℝ) := mul_pos hknf_pos hnf_pos
  have hdiv :
      (gridCount S (n + f n) : ℝ) / (k (n + f n) * ((n + f n : ℕ) : ℝ)) ≤
        ((n : ℝ) * k n + 2 * (f n : ℝ) * k (n + f n)) /
          (k (n + f n) * ((n + f n : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hstep hden_pos.le
  refine hdiv.trans_eq ?_
  have hcast : ((n + f n : ℕ) : ℝ) = (n : ℝ) + (f n : ℝ) := Nat.cast_add n (f n)
  rw [hcast]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hnf_ne : (n : ℝ) + (f n : ℝ) ≠ 0 := by rw [← hcast]; exact hnf_pos.ne'
  have hknf_ne : k (n + f n) ≠ 0 := hknf_pos.ne'
  have h1r_ne : 1 + (f n : ℝ) / (n : ℝ) ≠ 0 := by
    have : 0 ≤ (f n : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    linarith
  field_simp [hn_ne, hnf_ne, hknf_ne, h1r_ne]

/-- Sublinear step-size asymptotic density upper bound: if $f(n) = o(n)$ as $n \to \infty$, then
$$\liminf_{n \to \infty} \frac{|S \cap [1, n]^2|}{n k(n)} \le
  \liminf_{n \to \infty} \frac{k(n)}{k(n + f(n))}.$$ -/
theorem pointSetDensity_le_liminf_step_of_isLittleO {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) (hk : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n) {f : ℕ → ℕ}
    (hf : (fun n : ℕ ↦ (f n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    pointSetDensity S k ≤
      Filter.liminf (fun n : ℕ ↦ (((k n / k (n + f n)) : ℝ) : EReal)) Filter.atTop := by
  let a (n : ℕ) : ℝ := k n / k (n + f n)
  change pointSetDensity S k ≤ Filter.liminf (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hk
  have ha_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ a n := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    exact div_nonneg (hN₀ n hn).le (hN₀ (n + f n) (hn.trans (Nat.le_add_right n (f n)))).le
  have hL_nonneg : (0 : EReal) ≤ Filter.liminf (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop := by
    rw [le_liminf_iff]
    intro y hy
    induction y with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hy (not_lt_of_ge le_top)
    | coe c =>
      have hc : c < 0 := EReal.coe_lt_coe_iff.mp hy
      exact ha_nonneg.mono fun n hn ↦ EReal.coe_lt_coe_iff.mpr (hc.trans_le hn)
  generalize hL_eq : Filter.liminf (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop = L at hL_nonneg ⊢
  induction L with
  | top => exact le_top
  | bot => exact absurd hL_nonneg (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe v =>
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt_L :
        Filter.liminf (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop <
          ((v + ε / 2 : ℝ) : EReal) := by
      rw [hL_eq, EReal.coe_lt_coe_iff]
      linarith
    have hfreq := frequently_lt_of_liminf_lt_ereal hlt_L
    have hfo := hf.bound (by positivity : (0 : ℝ) < ε / 4)
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ a n ∧
          k n / ((1 + (f n : ℝ) / (n : ℝ)) * k (n + f n)) +
            2 * (f n : ℝ) / ((n + f n : ℕ) : ℝ) ≤ a n + ε / 2 := by
      filter_upwards [ha_nonneg, hfo, Filter.eventually_ge_atTop 1] with n han hfn hn1
      refine ⟨han, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hnf_ge : (n : ℝ) ≤ ((n + f n : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right n (f n)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hn_pos.le] at hfn
      have hterm1 : k n / ((1 + (f n : ℝ) / (n : ℝ)) * k (n + f n)) ≤ a n := by
        have hrew : k n / ((1 + (f n : ℝ) / (n : ℝ)) * k (n + f n)) =
            a n / (1 + (f n : ℝ) / (n : ℝ)) := by
          dsimp [a]
          rw [div_div, mul_comm (k (n + f n))]
        rw [hrew]
        have hge1 : 1 ≤ 1 + (f n : ℝ) / (n : ℝ) := by
          have : 0 ≤ (f n : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
          linarith
        exact div_le_self han hge1
      have hterm2 : 2 * (f n : ℝ) / ((n + f n : ℕ) : ℝ) ≤ ε / 2 := by
        calc
          2 * (f n : ℝ) / ((n + f n : ℕ) : ℝ) ≤ 2 * (f n : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hn_pos hnf_ge
          _ ≤ 2 * (ε / 4 * (n : ℝ)) / (n : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hn_pos.le
            linarith
          _ = ε / 2 := by field_simp [hn_pos.ne']; ring
      linarith
    have hfreq_le : ∃ᶠ n : ℕ in Filter.atTop,
        (((k n / ((1 + (f n : ℝ) / (n : ℝ)) * k (n + f n)) +
            2 * (f n : ℝ) / ((n + f n : ℕ) : ℝ)) : ℝ) : EReal) ≤ ((v + ε : ℝ) : EReal) := by
      refine (hfreq.and_eventually hev).mono fun n ⟨hn_lt, _, hn_le⟩ ↦ ?_
      rw [EReal.coe_lt_coe_iff] at hn_lt
      rw [EReal.coe_le_coe_iff]
      linarith
    exact (pointSetDensity_le_liminf_step hS hk f).trans (liminf_le_of_frequently_le' hfreq_le)

/-- Consecutive-ratio asymptotic density upper bound: for every extensible no-$(k(n)+1)$-in-line
set $S$ with $k(n) > 0$ eventually,
$$\liminf_{n \to \infty} \frac{|S \cap [1, n]^2|}{n k(n)} \le
  \liminf_{n \to \infty} \frac{k(n)}{k(n + 1)}.$$ -/
theorem pointSetDensity_le_liminf_ratio {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) (hk : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n) :
    pointSetDensity S k ≤
      Filter.liminf (fun n : ℕ ↦ (((k n / k (n + 1)) : ℝ) : EReal)) Filter.atTop := by
  have hf : (fun _ : ℕ ↦ ((1 : ℕ) : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Filter.eventually_gt_atTop ⌈1 / c⌉₊] with n hn
    have hn_gt : 1 / c < (n : ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn)
    have hn_pos : 0 < (n : ℝ) := by
      have : 0 < 1 / c := by positivity
      linarith
    simp only [Nat.cast_one, norm_one, Real.norm_of_nonneg hn_pos.le]
    have hmul : 1 < c * (n : ℝ) := (div_lt_iff₀' hc).mp hn_gt
    linarith
  exact pointSetDensity_le_liminf_step_of_isLittleO hS hk hf

/-- Multiplicative step-size asymptotic density upper bound: for every $c \in (1, 2)$ and every
extensible no-$(k(n)+1)$-in-line set $S$ with $k(n) > 0$ eventually,
$$\liminf_{n \to \infty} \frac{|S \cap [1, n]^2|}{n k(n)} \le
  \liminf_{n \to \infty} \left(\frac{k(n)}{c k(\lfloor c n \rfloor)} +
    \frac{2 (c - 1)}{c}\right).$$ -/
theorem pointSetDensity_le_liminf_mul_floor {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) (hk : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n) {c : ℝ}
    (hc : c ∈ Set.Ioo (1 : ℝ) 2) :
    pointSetDensity S k ≤
      Filter.liminf
        (fun n : ℕ ↦ (((k n / (c * k ⌊c * (n : ℝ)⌋₊) + 2 * (c - 1) / c) : ℝ) : EReal))
        Filter.atTop := by
  rcases hc with ⟨hc1, _⟩
  have hc_pos : 0 < c := by linarith
  have hc_sub_pos : 0 < c - 1 := by linarith
  let f (n : ℕ) : ℕ := ⌊c * (n : ℝ)⌋₊ - n
  let g (n : ℕ) : ℝ := k n / (c * k ⌊c * (n : ℝ)⌋₊) + 2 * (c - 1) / c
  change pointSetDensity S k ≤ Filter.liminf (fun n : ℕ ↦ ((g n : ℝ) : EReal)) Filter.atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hk
  let N₁ : ℕ := max (max N₀ 1) (⌈1 / (c - 1)⌉₊ + 1)
  have hev_floor : ∀ n : ℕ, N₁ ≤ n →
      1 ≤ n ∧ n + f n = ⌊c * (n : ℝ)⌋₊ ∧ 0 < k n ∧ 0 < k ⌊c * (n : ℝ)⌋₊ := by
    intro n hn
    have hn_N₀ : N₀ ≤ n := ((le_max_left N₀ 1).trans (le_max_left _ _)).trans hn
    have hn1 : 1 ≤ n := ((le_max_right N₀ 1).trans (le_max_left _ _)).trans hn
    have hn_ceil : ⌈1 / (c - 1)⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
    have hn_gt : 1 / (c - 1) < (n : ℝ) := by
      calc
        1 / (c - 1) ≤ (⌈1 / (c - 1)⌉₊ : ℝ) := Nat.le_ceil _
        _ < (n : ℝ) := by exact_mod_cast (by omega : ⌈1 / (c - 1)⌉₊ < n)
    have hcn_gt : (n : ℝ) + 1 < c * (n : ℝ) := by
      have := (div_lt_iff₀' hc_sub_pos).mp hn_gt
      linarith
    have hfloor_ge : n + 1 ≤ ⌊c * (n : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      push_cast
      linarith
    have hnf : n + f n = ⌊c * (n : ℝ)⌋₊ := by
      dsimp [f]
      omega
    refine ⟨hn1, hnf, hN₀ n hn_N₀, hN₀ ⌊c * (n : ℝ)⌋₊ (by omega)⟩
  have hg_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ g n := by
    filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
    obtain ⟨_, _, hkn, hkfl⟩ := hev_floor n hn
    dsimp [g]
    positivity
  have hL_nonneg : (0 : EReal) ≤ Filter.liminf (fun n : ℕ ↦ ((g n : ℝ) : EReal)) Filter.atTop := by
    rw [le_liminf_iff]
    intro y hy
    induction y with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hy (not_lt_of_ge le_top)
    | coe u =>
      have hu : u < 0 := EReal.coe_lt_coe_iff.mp hy
      exact hg_nonneg.mono fun n hn ↦ EReal.coe_lt_coe_iff.mpr (hu.trans_le hn)
  have hratio_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds c) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    refine ⟨max 1 (⌈1 / δ⌉₊ + 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_gt : 1 / δ < (n : ℝ) := by
      calc
        1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
        _ < (n : ℝ) := by exact_mod_cast (by omega : ⌈1 / δ⌉₊ < n)
    have hinv_lt : 1 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀' hδ).mp hn_gt
      linarith
    have hle : (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hgt : c * (n : ℝ) - 1 < (⌊c * (n : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : c - 1 / (n : ℝ) < (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) := by
        rw [lt_div_iff₀ hn_pos]
        have heq : (c - 1 / (n : ℝ)) * (n : ℝ) = c * (n : ℝ) - 1 := by
          field_simp [hn_pos.ne']
        linarith
      linarith
    · have : (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ≤ c := (div_le_iff₀ hn_pos).mpr hle
      linarith
  generalize hL_eq : Filter.liminf (fun n : ℕ ↦ ((g n : ℝ) : EReal)) Filter.atTop = L at hL_nonneg ⊢
  induction L with
  | top => exact le_top
  | bot => exact absurd hL_nonneg (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe v =>
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hv_nonneg : 0 ≤ v := EReal.coe_le_coe_iff.mp hL_nonneg
    have hlt_L :
        Filter.liminf (fun n : ℕ ↦ ((g n : ℝ) : EReal)) Filter.atTop <
          ((v + ε / 3 : ℝ) : EReal) := by
      rw [hL_eq, EReal.coe_lt_coe_iff]
      linarith
    have hfreq := frequently_lt_of_liminf_lt_ereal hlt_L
    let M : ℝ := v + ε / 3 + 1
    have hM_pos : 0 < M := by positivity
    have hmult_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ c / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) Filter.atTop
          (nhds 1) := by
      have h : Filter.Tendsto (fun n : ℕ ↦ c / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) Filter.atTop
          (nhds (c / c)) :=
        (tendsto_const_nhds (x := c)).div hratio_tendsto hc_pos.ne'
      rwa [div_self hc_pos.ne'] at h
    have hadd_tendsto :
        Filter.Tendsto
          (fun n : ℕ ↦ 2 * (1 - 1 / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)))) Filter.atTop
          (nhds (2 * (c - 1) / c)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)))
          Filter.atTop (nhds (1 / c)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div hratio_tendsto hc_pos.ne'
      have h2 : Filter.Tendsto
          (fun n : ℕ ↦ 2 * (1 - 1 / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)))) Filter.atTop
          (nhds (2 * (1 - 1 / c))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul 2
      have heq : 2 * (1 - 1 / c) = 2 * (c - 1) / c := by field_simp [hc_pos.ne']
      rwa [heq] at h2
    have hev_mult : ∀ᶠ n : ℕ in Filter.atTop,
        c / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) ≤ 1 + (ε / 3) / M := by
      filter_upwards [Metric.tendsto_nhds.mp hmult_tendsto ((ε / 3) / M) (by positivity)]
        with n hn
      rw [Real.dist_eq, abs_lt] at hn
      linarith
    have hev_add : ∀ᶠ n : ℕ in Filter.atTop,
        2 * (1 - 1 / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) ≤ 2 * (c - 1) / c + ε / 3 := by
      filter_upwards [Metric.tendsto_nhds.mp hadd_tendsto (ε / 3) (by positivity)] with n hn
      rw [Real.dist_eq, abs_lt] at hn
      linarith
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        N₁ ≤ n ∧
          c / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) ≤ 1 + (ε / 3) / M ∧
          2 * (1 - 1 / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) ≤ 2 * (c - 1) / c + ε / 3 :=
      (Filter.eventually_ge_atTop N₁).and (hev_mult.and hev_add)
    have hfreq_le : ∃ᶠ n : ℕ in Filter.atTop,
        (((k n / ((1 + (f n : ℝ) / (n : ℝ)) * k (n + f n)) +
            2 * (f n : ℝ) / ((n + f n : ℕ) : ℝ)) : ℝ) : EReal) ≤ ((v + ε : ℝ) : EReal) := by
      refine (hfreq.and_eventually hev).mono fun n ⟨hn_lt, hn_N₁, hmult_le, hadd_le⟩ ↦ ?_
      obtain ⟨hn1, hnf, hkn_pos, hkfl_pos⟩ := hev_floor n hn_N₁
      rw [EReal.coe_lt_coe_iff] at hn_lt
      rw [EReal.coe_le_coe_iff]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hfl_pos : (0 : ℝ) < (⌊c * (n : ℝ)⌋₊ : ℝ) := by
        rw [← hnf]
        exact_mod_cast (by omega : 0 < n + f n)
      have h1r_eq : 1 + (f n : ℝ) / (n : ℝ) = (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) := by
        have hcast : (n : ℝ) + (f n : ℝ) = (⌊c * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hnf
        rw [← hcast]
        field_simp [hn_pos.ne']
      have hterm1_eq :
          k n / ((1 + (f n : ℝ) / (n : ℝ)) * k (n + f n)) =
            (k n / (c * k ⌊c * (n : ℝ)⌋₊)) * (c / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) := by
        rw [h1r_eq, hnf]
        field_simp [hc_pos.ne', hkfl_pos.ne', hn_pos.ne', hfl_pos.ne']
      have hterm2_eq :
          2 * (f n : ℝ) / ((n + f n : ℕ) : ℝ) =
            2 * (1 - 1 / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) := by
        have hfn_cast : (f n : ℝ) = (⌊c * (n : ℝ)⌋₊ : ℝ) - (n : ℝ) := by
          have hcast : (n : ℝ) + (f n : ℝ) = (⌊c * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hnf
          linarith
        have hnf_cast : ((n + f n : ℕ) : ℝ) = (⌊c * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hnf
        rw [hfn_cast, hnf_cast]
        field_simp [hn_pos.ne', hfl_pos.ne']
      have ha_nonneg' : 0 ≤ k n / (c * k ⌊c * (n : ℝ)⌋₊) := by positivity
      have ha_le_M : k n / (c * k ⌊c * (n : ℝ)⌋₊) ≤ M := by
        dsimp [g] at hn_lt
        have : 0 < 2 * (c - 1) / c := by positivity
        dsimp [M]
        linarith
      have hterm1_le :
          k n / ((1 + (f n : ℝ) / (n : ℝ)) * k (n + f n)) ≤
            k n / (c * k ⌊c * (n : ℝ)⌋₊) + ε / 3 := by
        rw [hterm1_eq]
        calc
          (k n / (c * k ⌊c * (n : ℝ)⌋₊)) * (c / ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) ≤
              (k n / (c * k ⌊c * (n : ℝ)⌋₊)) * (1 + (ε / 3) / M) :=
            mul_le_mul_of_nonneg_left hmult_le ha_nonneg'
          _ = k n / (c * k ⌊c * (n : ℝ)⌋₊) +
              (k n / (c * k ⌊c * (n : ℝ)⌋₊)) * ((ε / 3) / M) := by ring
          _ ≤ k n / (c * k ⌊c * (n : ℝ)⌋₊) + M * ((ε / 3) / M) := by
            have hpos_div : 0 ≤ (ε / 3) / M := by positivity
            linarith [mul_le_mul_of_nonneg_right ha_le_M hpos_div]
          _ = k n / (c * k ⌊c * (n : ℝ)⌋₊) + ε / 3 := by
            rw [mul_div_cancel₀ _ hM_pos.ne']
      rw [hterm2_eq]
      dsimp [g] at hn_lt
      linarith
    exact (pointSetDensity_le_liminf_step hS hk f).trans (liminf_le_of_frequently_le' hfreq_le)

end Papers.arxiv_2606_02843

