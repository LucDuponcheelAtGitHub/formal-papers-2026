module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14059.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic

/-!
# Necessary Lower Bounds for the Refined-Direction Critical Exponent

This module establishes the necessary lower bounds on the refined-direction Kakeya critical
exponent on the finite Heisenberg group $\mathbb{H}_n(\mathbb{F}_q)$ under standard Lean axioms,
proving $\widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta) \ge \Phi_n(\alpha, \beta)$ across the unit
square $(\alpha, \beta) \in [0, 1]^2$ via four sharpness test-function families.

## Main declarations

- `one_le_ofReal_inv`, `inv_toReal_mem_Icc`, `ofReal_inv_toReal_inv`, `toReal_inv_ofReal_inv`,
  `criticalExponent_eq_tildeCriticalExponent`: reciprocal-exponent conversions between
  $(u, v) \in [1, \infty]^2$ and $(\alpha, \beta) \in [0, 1]^2$.
- `norm_toLp_charFun`, `le_norm_toLp_of_forall_mem_le`: counting-measure $\ell^u$ norm evaluation
  for characteristic functions and $\ell^v$ lower bounds on level subsets.
- `pointMass_quotient_ge`: point-mass test-function lower bound forcing $a \ge \phi_1$.
- `horizontalLine_quotient_ge`: single-horizontal-line lower bound forcing $a \ge \phi_2$.
- `axesSet`, `mem_axesSet_iff`, `axesSet_nonempty`, `card_axesSet_le`, `card_axesSet_eq`,
  `exists_mem_axesSet_symplecticForm_eq`, `axesSliceSet`, `mem_axesSliceSet_iff`,
  `card_axesSliceSet_eq`, `refinedMaximalOp_axesSliceSet_ge_one`, `axesSliceSet_quotient_ge`:
  coordinate-axes slice set meeting every symplectic affine hyperplane and forcing $a \ge \phi_3$.
- `refinedMaximalOp_univ_eq`, `constOne_quotient_ge`: constant-one test-function lower bound
  forcing $a \ge \phi_4$.
- `phi1_le_of_mem_admissibleExponents`–`phi4_le_of_mem_admissibleExponents`,
  `criticalPhase_le_of_mem_admissibleExponents`, `criticalExponent_ge_criticalPhase`,
  `notMem_admissibleExponents_of_lt_criticalPhase`, `tildeCriticalExponent_ge_criticalPhase`:
  admissible-exponent lower bounds and $\widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta) \ge
  \Phi_n(\alpha, \beta)$ on $[0, 1]^2$.

## Source correspondence

- Section 1.4 (`def:critical-exponent`, `eq:four-functionals`, `eq:Phi`): reciprocal-exponent
  bridge between `criticalExponent` and `tildeCriticalExponent`.
- Section 3, Proposition 3.1 (`sec:lower-bounds`, `prop:lower-bounds`, `eq:lower-bounds`,
  `eq:test-function-principle`, `eq:axes-set`, `eq:witnessing-line-final`): four sharpness test
  functions (`pointMass_quotient_ge`, `horizontalLine_quotient_ge`, `axesSliceSet_quotient_ge`,
  `constOne_quotient_ge`) and `tildeCriticalExponent_ge_criticalPhase`.
-/

public section

namespace Papers.arxiv_2608_14059

open scoped ENNReal LinearAlgebra.Projectivization

/-! ### Reciprocal-exponent conversion API between `[1, ∞]` and `[0, 1]` -/

/-- For $\alpha \in [0, 1]$, the reciprocal exponent $(\mathrm{ofReal}\,\alpha)^{-1}$ lies in
$[1, \infty]$. -/
theorem one_le_ofReal_inv {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (ENNReal.ofReal α)⁻¹ :=
  ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hα.2)

/-- For $1 \le u \le \infty$, the real reciprocal $(u^{-1}).\mathrm{toReal}$ lies in $[0, 1]$. -/
theorem inv_toReal_mem_Icc {u : ℝ≥0∞} (hu : 1 ≤ u) :
    (u⁻¹).toReal ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hu)).trans_eq
      ENNReal.toReal_one⟩

/-- Round-trip identity $(\mathrm{ofReal}\,(u^{-1}).\mathrm{toReal})^{-1} = u$ for $1 \le u$. -/
theorem ofReal_inv_toReal_inv {u : ℝ≥0∞} (hu : 1 ≤ u) :
    (ENNReal.ofReal (u⁻¹).toReal)⁻¹ = u := by
  have htop : u⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu).ne'
  rw [ENNReal.ofReal_toReal htop, inv_inv]

/-- Round-trip identity $(((\mathrm{ofReal}\,\alpha)^{-1})^{-1}).\mathrm{toReal} = \alpha$ for
$\alpha \in [0, 1]$. -/
theorem toReal_inv_ofReal_inv {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (((ENNReal.ofReal α)⁻¹)⁻¹).toReal = α := by
  rw [inv_inv, ENNReal.toReal_ofReal hα.1]

/-- Equivalence $A_n^{\mathrm{rd}}(u, v) = \widetilde{A}_n^{\mathrm{rd}}(1/u, 1/v)$ for
$1 \le u, v \le \infty$. -/
theorem criticalExponent_eq_tildeCriticalExponent {n : ℕ} {u v : ℝ≥0∞} (hu : 1 ≤ u)
    (hv : 1 ≤ v) :
    criticalExponent n u v = tildeCriticalExponent n (u⁻¹).toReal (v⁻¹).toReal := by
  rw [tildeCriticalExponent_def, ofReal_inv_toReal_inv hu, ofReal_inv_toReal_inv hv]

/-! ### Counting-measure `PiLp` norm helpers -/

/-- For $1 \le u \le \infty$ and a nonempty finite set $S$, the $\ell^u$ norm of $\mathbf{1}_S$
equals $|S|^{1/u}$. -/
theorem norm_toLp_charFun {α : Type*} [Fintype α] {u : ℝ≥0∞} (hu : 1 ≤ u) {S : Finset α}
    (hS : S.Nonempty) :
    ‖WithLp.toLp u (charFun S)‖ = (S.card : ℝ) ^ (u⁻¹).toReal := by
  classical
  rcases eq_or_ne u ⊤ with rfl | hutop
  · rw [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, PiLp.norm_eq_ciSup]
    obtain ⟨x₀, hx₀⟩ := hS
    have : Nonempty α := ⟨x₀⟩
    apply le_antisymm
    · refine ciSup_le fun x ↦ ?_
      rw [WithLp.ofLp_toLp, norm_charFun]
      split_ifs <;> norm_num
    · refine le_ciSup_of_le (Finite.bddAbove_range _) x₀ ?_
      rw [WithLp.ofLp_toLp, norm_charFun_of_mem hx₀]
  · have hpos : 0 < u.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hu).ne' hutop
    rw [PiLp.norm_eq_sum hpos, one_div, ← ENNReal.toReal_inv]
    have hterm : ∀ x : α, ‖charFun S x‖ ^ u.toReal = if x ∈ S then (1 : ℝ) else 0 := fun x ↦ by
      split_ifs with hx
      · rw [norm_charFun_of_mem hx, Real.one_rpow]
      · rw [norm_charFun_of_notMem hx, Real.zero_rpow hpos.ne']
    simp [hterm]

/-- Lower bound $c |T|^{1/v} \le \|g\|_{\ell^v}$ for a nonnegative function $g \ge c$ on a
nonempty finite subset $T$. -/
theorem le_norm_toLp_of_forall_mem_le {β : Type*} [Fintype β] {v : ℝ≥0∞} (hv : 1 ≤ v)
    {g : β → ℝ} (hg : ∀ y, 0 ≤ g y) {T : Finset β} (hT : T.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (hcT : ∀ y ∈ T, c ≤ g y) :
    c * (T.card : ℝ) ^ (v⁻¹).toReal ≤ ‖WithLp.toLp v g‖ := by
  have : Fact (1 ≤ v) := ⟨hv⟩
  rcases eq_or_ne v ⊤ with rfl | hvtop
  · rw [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
    obtain ⟨y₀, hy₀⟩ := hT
    calc
      c ≤ g y₀ := hcT y₀ hy₀
      _ = ‖g y₀‖ := (Real.norm_of_nonneg (hg y₀)).symm
      _ ≤ ‖WithLp.toLp ⊤ g‖ := PiLp.norm_apply_le (WithLp.toLp ⊤ g) y₀
  · have hpos : 0 < v.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hv).ne' hvtop
    rw [PiLp.norm_eq_sum hpos, one_div, ← ENNReal.toReal_inv]
    have hsub : (T.card : ℝ) * c ^ v.toReal ≤ ∑ y : β, ‖g y‖ ^ v.toReal := by
      calc
        (T.card : ℝ) * c ^ v.toReal = ∑ _y ∈ T, c ^ v.toReal := by simp
        _ ≤ ∑ y ∈ T, ‖g y‖ ^ v.toReal := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          rw [Real.norm_of_nonneg (hg y)]
          exact Real.rpow_le_rpow hc (hcT y hy) hpos.le
        _ ≤ ∑ y : β, ‖g y‖ ^ v.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun y _ _ ↦
            Real.rpow_nonneg (norm_nonneg (g y)) _
    have hc_pow : (c ^ v.toReal) ^ (v⁻¹).toReal = c := by
      rw [← Real.rpow_mul hc, ENNReal.toReal_inv, mul_inv_cancel₀ hpos.ne', Real.rpow_one]
    calc
      c * (T.card : ℝ) ^ (v⁻¹).toReal
        = (T.card : ℝ) ^ (v⁻¹).toReal * (c ^ v.toReal) ^ (v⁻¹).toReal := by
          rw [hc_pow, mul_comm]
      _ = ((T.card : ℝ) * c ^ v.toReal) ^ (v⁻¹).toReal :=
          (Real.mul_rpow (Nat.cast_nonneg T.card) (Real.rpow_nonneg hc _)).symm
      _ ≤ (∑ y : β, ‖g y‖ ^ v.toReal) ^ (v⁻¹).toReal :=
          Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg T.card) (Real.rpow_nonneg hc _))
            hsub ENNReal.toReal_nonneg

/-! ### Test function 1: point mass -/

/-- Point-mass lower bound $|\mathbb{F}|^{\phi_1(1/u, 1/v)} \|\mathbf{1}_{\{p_0\}}\|_{\ell^u} \le
\|\mathcal{M}^{\mathrm{rd}} \mathbf{1}_{\{p_0\}}\|_{\ell^v}$. -/
theorem pointMass_quotient_ge {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) (p₀ : HeisenbergN n 𝔽) :
    (Fintype.card 𝔽 : ℝ) ^ phi1 n (u⁻¹).toReal (v⁻¹).toReal *
        ‖WithLp.toLp u (charFun ({p₀} : Finset (HeisenbergN n 𝔽)))‖ ≤
      ‖WithLp.toLp v (refinedMaximalOp (charFun ({p₀} : Finset (HeisenbergN n 𝔽))))‖ := by
  classical
  set F : HeisenbergN n 𝔽 → ℂ := charFun ({p₀} : Finset (HeisenbergN n 𝔽))
  have hnormF : ‖WithLp.toLp u F‖ = 1 := by
    rw [norm_toLp_charFun hu (Finset.singleton_nonempty p₀), Finset.card_singleton, Nat.cast_one,
      Real.one_rpow]
  let S : Finset (HorizontalLine n 𝔽) := Finset.univ.filter fun L ↦ p₀ ∈ L.1
  let T : Finset (RefinedDirection n 𝔽) := S.image refinedDir
  have hScard : S.card = Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽)) := by
    rw [← card_linesThroughPoint p₀, Fintype.card_of_subtype S (fun _ ↦ by simp [S])]
  have hTcard : T.card = Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽)) := by
    have hinj : Set.InjOn refinedDir (S : Set (HorizontalLine n 𝔽)) :=
      (refinedDir_injOn_linesThroughPoint p₀).mono fun L hL ↦ (Finset.mem_filter.mp hL).2
    rw [Finset.card_image_of_injOn hinj, hScard]
  have hpow : Fintype.card 𝔽 ^ (2 * n - 1) ≤ T.card := by
    rw [hTcard]; exact pow_le_card_spatialDirections hn
  have hTne : T.Nonempty := Finset.card_pos.mp <|
    (pow_pos Fintype.card_pos (2 * n - 1)).trans_le hpow
  have hTge : ∀ ϑ ∈ T, 1 ≤ refinedMaximalOp F ϑ := by
    intro ϑ hϑ
    rcases Finset.mem_image.mp hϑ with ⟨L, hLS, rfl⟩
    have hp₀L : p₀ ∈ L.1 := (Finset.mem_filter.mp hLS).2
    have h1 : (1 : ℝ) ≤ ∑ p ∈ L.1, ‖F p‖ := by
      have hp₀1 : (1 : ℝ) = ‖F p₀‖ := (norm_charFun_of_mem (Finset.mem_singleton_self p₀)).symm
      rw [hp₀1]
      exact Finset.single_le_sum (fun p _ ↦ norm_nonneg (F p)) hp₀L
    exact h1.trans (sum_le_refinedMaximalOp F rfl)
  have hsub : (2 * (n : ℝ) - 1) = ((2 * n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by lia : 1 ≤ 2 * n)]; push_cast; rfl
  calc
    (Fintype.card 𝔽 : ℝ) ^ phi1 n (u⁻¹).toReal (v⁻¹).toReal * ‖WithLp.toLp u F‖
      = ((Fintype.card 𝔽 ^ (2 * n - 1) : ℕ) : ℝ) ^ (v⁻¹).toReal := by
        rw [hnormF, mul_one, phi1_apply, hsub, Real.rpow_mul (Nat.cast_nonneg _),
          Real.rpow_natCast, Nat.cast_pow]
    _ ≤ 1 * (T.card : ℝ) ^ (v⁻¹).toReal := by
        rw [one_mul]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpow) ENNReal.toReal_nonneg
    _ ≤ ‖WithLp.toLp v (refinedMaximalOp F)‖ :=
        le_norm_toLp_of_forall_mem_le hv (refinedMaximalOp_nonneg F) hTne zero_le_one hTge

/-! ### Test function 2: one horizontal line -/

/-- Single-horizontal-line lower bound $|\mathbb{F}|^{\phi_2(1/u, 1/v)} \|\mathbf{1}_L\|_{\ell^u}
\le \|\mathcal{M}^{\mathrm{rd}} \mathbf{1}_L\|_{\ell^v}$. -/
theorem horizontalLine_quotient_ge {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) (L : HorizontalLine n 𝔽) :
    (Fintype.card 𝔽 : ℝ) ^ phi2 n (u⁻¹).toReal (v⁻¹).toReal *
        ‖WithLp.toLp u (charFun L.1)‖ ≤
      ‖WithLp.toLp v (refinedMaximalOp (charFun L.1))‖ := by
  have : Fact (1 ≤ v) := ⟨hv⟩
  set q : ℕ := Fintype.card 𝔽
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hLne : L.1.Nonempty := Finset.card_pos.mp (card_horizontalLine L ▸ Fintype.card_pos)
  have hnormL : ‖WithLp.toLp u (charFun L.1)‖ = (q : ℝ) ^ (u⁻¹).toReal := by
    rw [norm_toLp_charFun hu hLne, card_horizontalLine L]
  have hsum : (q : ℝ) ≤ refinedMaximalOp (charFun L.1) (refinedDir L) := by
    have hLsum : ∑ p ∈ L.1, ‖charFun L.1 p‖ = (q : ℝ) := by
      calc
        ∑ p ∈ L.1, ‖charFun L.1 p‖ = ∑ _p ∈ L.1, (1 : ℝ) :=
          Finset.sum_congr rfl fun p hp ↦ norm_charFun_of_mem hp
        _ = (q : ℝ) := by simp [card_horizontalLine L, q]
    exact hLsum.symm.trans_le (sum_le_refinedMaximalOp (charFun L.1) rfl)
  calc
    (q : ℝ) ^ phi2 n (u⁻¹).toReal (v⁻¹).toReal * ‖WithLp.toLp u (charFun L.1)‖
      = (q : ℝ) ^ (1 - (u⁻¹).toReal + (u⁻¹).toReal) := by
        rw [hnormL, phi2_apply, ← Real.rpow_add hqpos]
    _ = (q : ℝ) := by rw [sub_add_cancel, Real.rpow_one]
    _ ≤ refinedMaximalOp (charFun L.1) (refinedDir L) := hsum
    _ = ‖refinedMaximalOp (charFun L.1) (refinedDir L)‖ :=
        (Real.norm_of_nonneg (refinedMaximalOp_nonneg (charFun L.1) (refinedDir L))).symm
    _ ≤ ‖WithLp.toLp v (refinedMaximalOp (charFun L.1))‖ :=
        PiLp.norm_apply_le (WithLp.toLp v (refinedMaximalOp (charFun L.1))) (refinedDir L)

/-! ### Test function 3: coordinate-axes slice set realizing every refined direction -/

/-- Union $\mathcal{B} \subset \mathbb{F}^n \times \mathbb{F}^n$ of the $2n$ standard coordinate
lines in `HorizontalSpace n 𝔽`. -/
noncomputable def axesSet (n : ℕ) (𝔽 : Type*) [CommRing 𝔽] [Fintype 𝔽] :
    Finset (HorizontalSpace n 𝔽) := by
  classical
  exact Finset.univ.biUnion fun i : Fin n ↦
    (Finset.univ.image fun s : 𝔽 ↦ s • ((Pi.single i 1, 0) : HorizontalSpace n 𝔽)) ∪
      (Finset.univ.image fun s : 𝔽 ↦ s • ((0, Pi.single i 1) : HorizontalSpace n 𝔽))

/-- Membership characterization for `axesSet n 𝔽`. -/
@[simp] theorem mem_axesSet_iff {n : ℕ} {𝔽 : Type*} [CommRing 𝔽] [Fintype 𝔽]
    {z : HorizontalSpace n 𝔽} :
    z ∈ axesSet n 𝔽 ↔
      ∃ (i : Fin n) (s : 𝔽),
        z = s • ((Pi.single i 1, 0) : HorizontalSpace n 𝔽) ∨
          z = s • ((0, Pi.single i 1) : HorizontalSpace n 𝔽) := by
  classical
  simp only [axesSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨i, ⟨s, rfl⟩ | ⟨s, rfl⟩⟩
    · exact ⟨i, s, Or.inl rfl⟩
    · exact ⟨i, s, Or.inr rfl⟩
  · rintro ⟨i, s, rfl | rfl⟩
    · exact ⟨i, Or.inl ⟨s, rfl⟩⟩
    · exact ⟨i, Or.inr ⟨s, rfl⟩⟩

/-- Nonemptiness of `axesSet n 𝔽` for $n \ge 1$. -/
theorem axesSet_nonempty {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [CommRing 𝔽] [Fintype 𝔽] :
    (axesSet n 𝔽).Nonempty :=
  ⟨0, mem_axesSet_iff.mpr ⟨⟨0, hn⟩, 0, Or.inl (zero_smul _ _).symm⟩⟩

/-- Cardinality bound $|\mathcal{B}| \le 2n |\mathbb{F}|$ (and nonemptiness for $n \ge 1$). -/
theorem card_axesSet_le {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [CommRing 𝔽] [Fintype 𝔽] :
    (axesSet n 𝔽).Nonempty ∧ (axesSet n 𝔽).card ≤ 2 * n * Fintype.card 𝔽 := by
  classical
  refine ⟨axesSet_nonempty hn, ?_⟩
  unfold axesSet
  calc
    (Finset.univ.biUnion fun i : Fin n ↦
        (Finset.univ.image fun s : 𝔽 ↦ s • ((Pi.single i 1, 0) : HorizontalSpace n 𝔽)) ∪
          (Finset.univ.image fun s : 𝔽 ↦ s • ((0, Pi.single i 1) : HorizontalSpace n 𝔽))).card
      ≤ ∑ _i : Fin n, 2 * Fintype.card 𝔽 := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [two_mul]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    _ = 2 * n * Fintype.card 𝔽 := by simp [Nat.mul_comm, Nat.mul_left_comm]

/-- Exact cardinality $|\mathcal{B}| = 1 + 2n(|\mathbb{F}| - 1)$ over a finite field for
$n \ge 1$. -/
theorem card_axesSet_eq {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] :
    (axesSet n 𝔽).card = 1 + 2 * n * (Fintype.card 𝔽 - 1) := by
  classical
  have h0 : (0 : HorizontalSpace n 𝔽) ∈ axesSet n 𝔽 :=
    mem_axesSet_iff.mpr ⟨⟨0, hn⟩, 0, Or.inl (zero_smul _ _).symm⟩
  let nz : Finset 𝔽 := Finset.univ.erase 0
  have hnz_card : nz.card = Fintype.card 𝔽 - 1 := by simp [nz]
  let f : Fin n ⊕ Fin n → 𝔽 → HorizontalSpace n 𝔽 :=
    Sum.elim (fun i s ↦ s • ((Pi.single i 1, 0) : HorizontalSpace n 𝔽))
      (fun i s ↦ s • ((0, Pi.single i 1) : HorizontalSpace n 𝔽))
  have herase : (axesSet n 𝔽).erase 0 =
      (Finset.univ ×ˢ nz).image (fun p : (Fin n ⊕ Fin n) × 𝔽 ↦ f p.1 p.2) := by
    ext z
    simp only [Finset.mem_erase, mem_axesSet_iff, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and, and_true, Prod.exists, nz, f]
    constructor
    · rintro ⟨hz0, i, s, rfl | rfl⟩
      · exact ⟨Sum.inl i, s, fun hs ↦ hz0 (by simp [hs]), rfl⟩
      · exact ⟨Sum.inr i, s, fun hs ↦ hz0 (by simp [hs]), rfl⟩
    · rintro ⟨i | i, s, hs0, rfl⟩
      · refine ⟨fun hz ↦ hs0 ?_, i, s, Or.inl rfl⟩
        simpa using congrFun (congrArg Prod.fst hz) i
      · refine ⟨fun hz ↦ hs0 ?_, i, s, Or.inr rfl⟩
        simpa using congrFun (congrArg Prod.snd hz) i
  have hinj : Set.InjOn (fun p : (Fin n ⊕ Fin n) × 𝔽 ↦ f p.1 p.2)
      ((Finset.univ ×ˢ nz : Finset ((Fin n ⊕ Fin n) × 𝔽)) : Set ((Fin n ⊕ Fin n) × 𝔽)) := by
    rintro ⟨a₁, s₁⟩ h₁ ⟨a₂, s₂⟩ _ hEq
    have hs₁ : s₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h₁).2).1
    rcases a₁ with i₁ | i₁ <;> rcases a₂ with i₂ | i₂
    · have hi : i₁ = i₂ := by
        by_contra hne
        have hval := congrFun (congrArg Prod.fst hEq) i₁
        simp [f, Pi.single_eq_of_ne hne, hs₁] at hval
      subst hi
      have hs : s₁ = s₂ := by simpa [f] using congrFun (congrArg Prod.fst hEq) i₁
      rw [hs]
    · exfalso
      have hval := congrFun (congrArg Prod.fst hEq) i₁
      simp [f, hs₁] at hval
    · exfalso
      have hval := congrFun (congrArg Prod.snd hEq) i₁
      simp [f, hs₁] at hval
    · have hi : i₁ = i₂ := by
        by_contra hne
        have hval := congrFun (congrArg Prod.snd hEq) i₁
        simp [f, Pi.single_eq_of_ne hne, hs₁] at hval
      subst hi
      have hs : s₁ = s₂ := by simpa [f] using congrFun (congrArg Prod.snd hEq) i₁
      rw [hs]
  have hcard_erase : ((axesSet n 𝔽).erase 0).card = 2 * n * (Fintype.card 𝔽 - 1) := by
    rw [herase, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, ← two_mul, hnz_card]
  have hadd := Finset.card_erase_add_one h0
  lia

/-- For every nonzero $w \in V$ and $c \in \mathbb{F}$, `axesSet n 𝔽` meets the symplectic affine
hyperplane $\{z \in V : \sigma(z, w) = c\}$. -/
theorem exists_mem_axesSet_symplecticForm_eq {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) (c : 𝔽) :
    ∃ z ∈ axesSet n 𝔽, symplecticForm n 𝔽 z w = c := by
  have hcoord : (∃ i : Fin n, w.2 i ≠ 0) ∨ (∃ i : Fin n, w.1 i ≠ 0) := by
    by_contra! hzero
    exact hw (Prod.ext (funext hzero.2) (funext hzero.1))
  rcases hcoord with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨(c * (w.2 i)⁻¹) • ((Pi.single i 1, 0) : HorizontalSpace n 𝔽),
      mem_axesSet_iff.mpr ⟨i, c * (w.2 i)⁻¹, Or.inl rfl⟩, ?_⟩
    rw [LinearMap.BilinForm.smul_left, symplecticForm_apply, single_dotProduct, one_mul,
      zero_dotProduct, sub_zero, mul_assoc, inv_mul_cancel₀ hi, mul_one]
  · refine ⟨(-(c * (w.1 i)⁻¹)) • ((0, Pi.single i 1) : HorizontalSpace n 𝔽),
      mem_axesSet_iff.mpr ⟨i, -(c * (w.1 i)⁻¹), Or.inr rfl⟩, ?_⟩
    rw [LinearMap.BilinForm.smul_left, symplecticForm_apply, zero_dotProduct, single_dotProduct,
      one_mul, zero_sub, neg_mul_neg, mul_assoc, inv_mul_cancel₀ hi, mul_one]

/-- Central-slice embedding $E = \{(z, 0) : z \in \mathcal{B}\} \subset \mathbb{H}_n(\mathbb{F})$
of `axesSet n 𝔽`. -/
noncomputable def axesSliceSet (n : ℕ) (𝔽 : Type*) [CommRing 𝔽] [Fintype 𝔽] :
    Finset (HeisenbergN n 𝔽) := by
  classical exact (axesSet n 𝔽).image fun z ↦ ⟨z, 0⟩

/-- Membership characterization for `axesSliceSet n 𝔽`. -/
@[simp] theorem mem_axesSliceSet_iff {n : ℕ} {𝔽 : Type*} [CommRing 𝔽] [Fintype 𝔽]
    {p : HeisenbergN n 𝔽} :
    p ∈ axesSliceSet n 𝔽 ↔ p.z ∈ axesSet n 𝔽 ∧ p.t = 0 := by
  classical
  simp only [axesSliceSet, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨hz, rfl⟩
  · rintro ⟨hz, ht⟩; exact ⟨p.z, hz, HeisenbergN.ext rfl ht.symm⟩

/-- Cardinality identity $|E| = |\mathcal{B}|$ for `axesSliceSet n 𝔽`. -/
theorem card_axesSliceSet_eq {n : ℕ} {𝔽 : Type*} [CommRing 𝔽] [Fintype 𝔽] :
    (axesSliceSet n 𝔽).card = (axesSet n 𝔽).card := by
  classical
  unfold axesSliceSet
  exact Finset.card_image_of_injective _ fun z₁ z₂ h ↦ congrArg HeisenbergN.z h

/-- At every refined direction $\vartheta \in \mathcal{D}_n$, a horizontal line in direction
$\vartheta$ meets `axesSliceSet n 𝔽`, giving $\mathcal{M}^{\mathrm{rd}} \mathbf{1}_E(\vartheta)
\ge 1$. -/
theorem refinedMaximalOp_axesSliceSet_ge_one {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (ϑ : RefinedDirection n 𝔽) :
    1 ≤ refinedMaximalOp (charFun (axesSliceSet n 𝔽)) ϑ := by
  obtain ⟨w, hw, c, rfl⟩ := exists_rep_refinedDirection ϑ
  obtain ⟨zϑ, hzϑ, hσ⟩ := exists_mem_axesSet_symplecticForm_eq hw c
  let pϑ : HeisenbergN n 𝔽 := ⟨zϑ, 0⟩
  let L : HorizontalLine n 𝔽 := mkHorizontalLine pϑ hw
  have hDir : refinedDir L = mkRefinedDirection hw c := by
    simp [L, pϑ, hσ]
  have hpL : pϑ ∈ L.1 := by
    rw [coe_mkHorizontalLine]
    exact self_mem_horizontalLinePts pϑ w
  have hpE : pϑ ∈ axesSliceSet n 𝔽 := mem_axesSliceSet_iff.mpr ⟨hzϑ, rfl⟩
  have h1 : (1 : ℝ) ≤ ∑ p ∈ L.1, ‖charFun (axesSliceSet n 𝔽) p‖ := by
    have hp1 : (1 : ℝ) = ‖charFun (axesSliceSet n 𝔽) pϑ‖ := (norm_charFun_of_mem hpE).symm
    rw [hp1]
    exact Finset.single_le_sum (fun p _ ↦ norm_nonneg _) hpL
  exact h1.trans (sum_le_refinedMaximalOp (charFun (axesSliceSet n 𝔽)) hDir)

/-- Coordinate-axes slice lower bound $(2n)^{-1/u} |\mathbb{F}|^{\phi_3(1/u, 1/v)}
\|\mathbf{1}_E\|_{\ell^u} \le \|\mathcal{M}^{\mathrm{rd}} \mathbf{1}_E\|_{\ell^v}$. -/
theorem axesSliceSet_quotient_ge {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (2 * (n : ℝ)) ^ (-(u⁻¹).toReal) *
        (Fintype.card 𝔽 : ℝ) ^ phi3 n (u⁻¹).toReal (v⁻¹).toReal *
        ‖WithLp.toLp u (charFun (axesSliceSet n 𝔽))‖ ≤
      ‖WithLp.toLp v (refinedMaximalOp (charFun (axesSliceSet n 𝔽)))‖ := by
  set q : ℕ := Fintype.card 𝔽
  set E : Finset (HeisenbergN n 𝔽) := axesSliceSet n 𝔽
  set α : ℝ := (u⁻¹).toReal
  set β : ℝ := (v⁻¹).toReal
  have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases card_axesSet_le (𝔽 := 𝔽) hn with ⟨hBne, hBcard⟩
  have hEne : E.Nonempty := by
    rcases hBne with ⟨z, hz⟩
    exact ⟨⟨z, 0⟩, mem_axesSliceSet_iff.mpr ⟨hz, rfl⟩⟩
  have hEcard : (E.card : ℝ) ≤ 2 * (n : ℝ) * (q : ℝ) := by
    have hnat : E.card ≤ 2 * n * q := (card_axesSliceSet_eq (n := n) (𝔽 := 𝔽)).trans_le hBcard
    exact_mod_cast hnat
  have hnormE : ‖WithLp.toLp u (charFun E)‖ ≤ (2 * (n : ℝ)) ^ α * (q : ℝ) ^ α := by
    rw [norm_toLp_charFun hu hEne]
    calc
      (E.card : ℝ) ^ α ≤ (2 * (n : ℝ) * (q : ℝ)) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hEcard ENNReal.toReal_nonneg
      _ = (2 * (n : ℝ)) ^ α * (q : ℝ) ^ α :=
        Real.mul_rpow h2npos.le hqpos.le
  let T : Finset (RefinedDirection n 𝔽) := Finset.univ
  have hpow : q ^ (2 * n) ≤ T.card := by
    simpa [T, q] using pow_le_card_refinedDirection (𝔽 := 𝔽) hn
  have hTne : T.Nonempty := Finset.card_pos.mp <|
    (pow_pos Fintype.card_pos (2 * n)).trans_le hpow
  calc
    (2 * (n : ℝ)) ^ (-α) * (q : ℝ) ^ phi3 n α β * ‖WithLp.toLp u (charFun E)‖
      ≤ (2 * (n : ℝ)) ^ (-α) * (q : ℝ) ^ phi3 n α β * ((2 * (n : ℝ)) ^ α * (q : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left hnormE
          (mul_nonneg (Real.rpow_nonneg h2npos.le _) (Real.rpow_nonneg hqpos.le _))
    _ = ((2 * (n : ℝ)) ^ (-α) * (2 * (n : ℝ)) ^ α) *
          ((q : ℝ) ^ (2 * (n : ℝ) * β - α) * (q : ℝ) ^ α) := by
        rw [phi3_apply]; ring
    _ = ((q ^ (2 * n) : ℕ) : ℝ) ^ β := by
        have h2n : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; rfl
        rw [← Real.rpow_add h2npos, neg_add_cancel, Real.rpow_zero, one_mul,
          ← Real.rpow_add hqpos, sub_add_cancel, h2n, Real.rpow_mul hqpos.le,
          Real.rpow_natCast, Nat.cast_pow]
    _ ≤ 1 * (T.card : ℝ) ^ β := by
        rw [one_mul]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpow) ENNReal.toReal_nonneg
    _ ≤ ‖WithLp.toLp v (refinedMaximalOp (charFun E))‖ :=
        le_norm_toLp_of_forall_mem_le hv (refinedMaximalOp_nonneg _) hTne zero_le_one
          fun ϑ _ ↦ refinedMaximalOp_axesSliceSet_ge_one ϑ

/-! ### Test function 4: constant function one -/

/-- For the constant function $\mathbf{1}_{\mathbb{H}_n(\mathbb{F})}$, the maximal operator takes
the constant value $|\mathbb{F}|$ at every refined direction. -/
theorem refinedMaximalOp_univ_eq {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (ϑ : RefinedDirection n 𝔽) :
    refinedMaximalOp (charFun (Finset.univ : Finset (HeisenbergN n 𝔽))) ϑ =
      (Fintype.card 𝔽 : ℝ) := by
  have hline : ∀ L : HorizontalLine n 𝔽,
      ∑ p ∈ L.1, ‖charFun (Finset.univ : Finset (HeisenbergN n 𝔽)) p‖ = (Fintype.card 𝔽 : ℝ) := by
    intro L
    calc
      ∑ p ∈ L.1, ‖charFun (Finset.univ : Finset (HeisenbergN n 𝔽)) p‖
        = ∑ _p ∈ L.1, (1 : ℝ) :=
          Finset.sum_congr rfl fun p _ ↦ norm_charFun_of_mem (Finset.mem_univ p)
      _ = (Fintype.card 𝔽 : ℝ) := by simp [card_horizontalLine L]
  apply le_antisymm
  · exact refinedMaximalOp_le_iff.mpr fun L _ ↦ (hline L).le
  · obtain ⟨L, hL⟩ := refinedDir_surjective ϑ
    exact (hline L).symm.trans_le (sum_le_refinedMaximalOp _ hL)

/-- Constant-one lower bound $|\mathbb{F}|^{\phi_4(1/u, 1/v)} \|\mathbf{1}\|_{\ell^u} \le
\|\mathcal{M}^{\mathrm{rd}} \mathbf{1}\|_{\ell^v}$. -/
theorem constOne_quotient_ge {n : ℕ} (hn : 1 ≤ n) {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (Fintype.card 𝔽 : ℝ) ^ phi4 n (u⁻¹).toReal (v⁻¹).toReal *
        ‖WithLp.toLp u (charFun (Finset.univ : Finset (HeisenbergN n 𝔽)))‖ ≤
      ‖WithLp.toLp v (refinedMaximalOp (charFun (Finset.univ : Finset (HeisenbergN n 𝔽))))‖ := by
  set q : ℕ := Fintype.card 𝔽
  set U : Finset (HeisenbergN n 𝔽) := Finset.univ
  set α : ℝ := (u⁻¹).toReal
  set β : ℝ := (v⁻¹).toReal
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnormU : ‖WithLp.toLp u (charFun U)‖ = (q : ℝ) ^ ((2 * (n : ℝ) + 1) * α) := by
    have h2n1 : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
    rw [norm_toLp_charFun hu Finset.univ_nonempty, Finset.card_univ, card_heisenbergN,
      Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le, h2n1]
  let T : Finset (RefinedDirection n 𝔽) := Finset.univ
  have hpow : q ^ (2 * n) ≤ T.card := by
    simpa [T, q] using pow_le_card_refinedDirection (𝔽 := 𝔽) hn
  have hTne : T.Nonempty := Finset.card_pos.mp <|
    (pow_pos Fintype.card_pos (2 * n)).trans_le hpow
  calc
    (q : ℝ) ^ phi4 n α β * ‖WithLp.toLp u (charFun U)‖
      = (q : ℝ) ^ (phi4 n α β + (2 * (n : ℝ) + 1) * α) := by
        rw [hnormU, ← Real.rpow_add hqpos]
    _ = (q : ℝ) * ((q ^ (2 * n) : ℕ) : ℝ) ^ β := by
        have hexp : phi4 n α β + (2 * (n : ℝ) + 1) * α = 1 + ((2 * n : ℕ) : ℝ) * β := by
          rw [phi4_apply]; push_cast; ring
        rw [hexp, Real.rpow_add hqpos, Real.rpow_one, Real.rpow_mul hqpos.le, Real.rpow_natCast,
          Nat.cast_pow]
    _ ≤ (q : ℝ) * (T.card : ℝ) ^ β :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpow) ENNReal.toReal_nonneg)
          hqpos.le
    _ ≤ ‖WithLp.toLp v (refinedMaximalOp (charFun U))‖ :=
        le_norm_toLp_of_forall_mem_le hv (refinedMaximalOp_nonneg _) hTne hqpos.le
          fun ϑ _ ↦ (refinedMaximalOp_univ_eq ϑ).ge

/-! ### Asymptotic prime comparison and lower bound on the critical exponent -/

private theorem le_of_forall_odd_prime_rpow_le {c₀ C a b : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C)
    (h : ∀ p : ℕ, p.Prime → 3 ≤ p → c₀ * (p : ℝ) ^ b ≤ C * (p : ℝ) ^ a) :
    b ≤ a := by
  by_contra! hab
  have hsub : 0 < b - a := sub_pos.mpr hab
  let M : ℝ := max 3 ((C / c₀) ^ (1 / (b - a)))
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (⌈M⌉₊ + 1)
  have hMp : M < (p : ℝ) := by
    calc
      M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
      _ < (⌈M⌉₊ : ℝ) + 1 := lt_add_one _
      _ ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hp3_real : (3 : ℝ) < (p : ℝ) := (le_max_left 3 _).trans_lt hMp
  have hp3 : 3 ≤ p := by
    have : 3 < p := by exact_mod_cast hp3_real
    exact this.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiv_pos : 0 < C / c₀ := div_pos hC hc₀
  have hrpow_lt : C / c₀ < (p : ℝ) ^ (b - a) := by
    have hbase_lt : (C / c₀) ^ (1 / (b - a)) < (p : ℝ) := (le_max_right 3 _).trans_lt hMp
    calc
      C / c₀ = ((C / c₀) ^ (1 / (b - a))) ^ (b - a) := by
        rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hsub.ne', Real.rpow_one]
      _ < (p : ℝ) ^ (b - a) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hdiv_pos.le _) hbase_lt hsub
  have hmul_lt : C < c₀ * (p : ℝ) ^ (b - a) := by
    have := mul_lt_mul_of_pos_left hrpow_lt hc₀
    rwa [mul_div_cancel₀ C hc₀.ne'] at this
  have hstrict : C * (p : ℝ) ^ a < c₀ * (p : ℝ) ^ b := by
    calc
      C * (p : ℝ) ^ a < (c₀ * (p : ℝ) ^ (b - a)) * (p : ℝ) ^ a :=
        mul_lt_mul_of_pos_right hmul_lt (Real.rpow_pos_of_pos hp_pos a)
      _ = c₀ * ((p : ℝ) ^ (b - a) * (p : ℝ) ^ a) := by ring
      _ = c₀ * (p : ℝ) ^ b := by rw [← Real.rpow_add hp_pos, sub_add_cancel]
  exact hstrict.not_ge (h p hp hp3)

private theorem norm_toLp_charFun_pos {α : Type*} [Fintype α] {u : ℝ≥0∞} (hu : 1 ≤ u)
    {S : Finset α} (hS : S.Nonempty) :
    0 < ‖WithLp.toLp u (charFun S)‖ := by
  rw [norm_toLp_charFun hu hS]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hS.card_pos) _

private theorem le_of_mem_admissibleExponents_of_testFun {n : ℕ} {u v : ℝ≥0∞} {a b c₀ : ℝ}
    (hc₀ : 0 < c₀) (ha : a ∈ admissibleExponents n u v)
    (htest : ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽], Odd (Fintype.card 𝔽) →
      ∃ F : HeisenbergN n 𝔽 → ℂ, 0 < ‖WithLp.toLp u F‖ ∧
        c₀ * (Fintype.card 𝔽 : ℝ) ^ b * ‖WithLp.toLp u F‖ ≤
          ‖WithLp.toLp v (refinedMaximalOp F)‖) :
    b ≤ a := by
  rcases (mem_admissibleExponents_iff.mp ha).2 with ⟨C, hC, hBound⟩
  refine le_of_forall_odd_prime_rpow_le hc₀ hC fun p hp hp3 ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card p]; exact hp.odd_of_ne_two (by lia)
  obtain ⟨F, hpos, hF⟩ := htest (ZMod p) hodd
  have hle := hF.trans (hBound (ZMod p) hodd F)
  rw [ZMod.card p] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- Every admissible exponent dominates $\phi_1(1/u, 1/v)$. -/
theorem phi1_le_of_mem_admissibleExponents {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu : 1 ≤ u)
    (hv : 1 ≤ v) {a : ℝ} (ha : a ∈ admissibleExponents n u v) :
    phi1 n (u⁻¹).toReal (v⁻¹).toReal ≤ a := by
  refine le_of_mem_admissibleExponents_of_testFun zero_lt_one ha fun 𝔽 _ _ _ ↦ ?_
  refine ⟨charFun ({(1 : HeisenbergN n 𝔽)} : Finset (HeisenbergN n 𝔽)),
    norm_toLp_charFun_pos hu (Finset.singleton_nonempty 1), ?_⟩
  simpa only [one_mul] using pointMass_quotient_ge hn hu hv (1 : HeisenbergN n 𝔽)

/-- Every admissible exponent dominates $\phi_2(1/u, 1/v)$. -/
theorem phi2_le_of_mem_admissibleExponents {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu : 1 ≤ u)
    (hv : 1 ≤ v) {a : ℝ} (ha : a ∈ admissibleExponents n u v) :
    phi2 n (u⁻¹).toReal (v⁻¹).toReal ≤ a := by
  refine le_of_mem_admissibleExponents_of_testFun zero_lt_one ha fun 𝔽 _ _ _ ↦ ?_
  let w : HorizontalSpace n 𝔽 := (Pi.single ⟨0, hn⟩ 1, 0)
  have hw : w ≠ 0 := fun h0 ↦
    (one_ne_zero (α := 𝔽)) (by simpa [w] using congrFun (congrArg Prod.fst h0) ⟨0, hn⟩)
  let L : HorizontalLine n 𝔽 := mkHorizontalLine 1 hw
  have hLne : L.1.Nonempty := Finset.card_pos.mp (card_horizontalLine L ▸ Fintype.card_pos)
  refine ⟨charFun L.1, norm_toLp_charFun_pos hu hLne, ?_⟩
  simpa only [one_mul] using horizontalLine_quotient_ge hu hv L

/-- Every admissible exponent dominates $\phi_3(1/u, 1/v)$. -/
theorem phi3_le_of_mem_admissibleExponents {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu : 1 ≤ u)
    (hv : 1 ≤ v) {a : ℝ} (ha : a ∈ admissibleExponents n u v) :
    phi3 n (u⁻¹).toReal (v⁻¹).toReal ≤ a := by
  have hc₀ : 0 < (2 * (n : ℝ)) ^ (-(u⁻¹).toReal) :=
    Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ)) _
  refine le_of_mem_admissibleExponents_of_testFun hc₀ ha fun 𝔽 _ _ _ ↦ ?_
  have hEne : (axesSliceSet n 𝔽).Nonempty := by
    rcases axesSet_nonempty hn (𝔽 := 𝔽) with ⟨z, hz⟩
    exact ⟨⟨z, 0⟩, mem_axesSliceSet_iff.mpr ⟨hz, rfl⟩⟩
  exact ⟨charFun (axesSliceSet n 𝔽), norm_toLp_charFun_pos hu hEne,
    axesSliceSet_quotient_ge hn hu hv⟩

/-- Every admissible exponent dominates $\phi_4(1/u, 1/v)$. -/
theorem phi4_le_of_mem_admissibleExponents {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu : 1 ≤ u)
    (hv : 1 ≤ v) {a : ℝ} (ha : a ∈ admissibleExponents n u v) :
    phi4 n (u⁻¹).toReal (v⁻¹).toReal ≤ a := by
  refine le_of_mem_admissibleExponents_of_testFun zero_lt_one ha fun 𝔽 _ _ _ ↦ ?_
  refine ⟨charFun (Finset.univ : Finset (HeisenbergN n 𝔽)),
    norm_toLp_charFun_pos hu Finset.univ_nonempty, ?_⟩
  simpa only [one_mul] using constOne_quotient_ge hn hu hv (𝔽 := 𝔽)

/-- Every admissible exponent $a \in \mathrm{admissibleExponents}(n, u, v)$ satisfies
$\Phi_n(1/u, 1/v) \le a$. -/
theorem criticalPhase_le_of_mem_admissibleExponents {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) {a : ℝ} (ha : a ∈ admissibleExponents n u v) :
    criticalPhase n (u⁻¹).toReal (v⁻¹).toReal ≤ a :=
  criticalPhase_le_iff.mpr
    ⟨phi1_le_of_mem_admissibleExponents hn hu hv ha,
     phi2_le_of_mem_admissibleExponents hn hu hv ha,
     phi3_le_of_mem_admissibleExponents hn hu hv ha,
     phi4_le_of_mem_admissibleExponents hn hu hv ha⟩

/-- Necessary lower bound $\Phi_n(1/u, 1/v) \le A_n^{\mathrm{rd}}(u, v)$ for $n \ge 1$ and
$1 \le u, v \le \infty$. -/
theorem criticalExponent_ge_criticalPhase {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) :
    criticalPhase n (u⁻¹).toReal (v⁻¹).toReal ≤ criticalExponent n u v :=
  le_criticalExponent hu hv fun _ ha ↦ criticalPhase_le_of_mem_admissibleExponents hn hu hv ha

/-- No exponent strictly below $\Phi_n(1/u, 1/v)$ belongs to
$\mathrm{admissibleExponents}(n, u, v)$. -/
theorem notMem_admissibleExponents_of_lt_criticalPhase {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) {a : ℝ}
    (ha : a < criticalPhase n (u⁻¹).toReal (v⁻¹).toReal) :
    a ∉ admissibleExponents n u v :=
  fun hmem ↦ ha.not_ge (criticalPhase_le_of_mem_admissibleExponents hn hu hv hmem)

/-- Necessary lower bound $\Phi_n(\alpha, \beta) \le \widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta)$
for all $(\alpha, \beta) \in [0, 1]^2$ and $n \ge 1$. -/
theorem tildeCriticalExponent_ge_criticalPhase {n : ℕ} (hn : 1 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    criticalPhase n α β ≤ tildeCriticalExponent n α β := by
  rw [tildeCriticalExponent_def]
  have hu : 1 ≤ (ENNReal.ofReal α)⁻¹ := one_le_ofReal_inv hα
  have hv : 1 ≤ (ENNReal.ofReal β)⁻¹ := one_le_ofReal_inv hβ
  have h := criticalExponent_ge_criticalPhase (n := n) hn hu hv
  rwa [toReal_inv_ofReal_inv hα, toReal_inv_ofReal_inv hβ] at h

end Papers.arxiv_2608_14059
