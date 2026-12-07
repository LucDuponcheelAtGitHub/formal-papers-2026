module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08478.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Explicit Lower-Bound Codes and Minimality Examples

This module constructs the explicit binary `[\mathcal{E}, 11, 3]` code from Section 6 together
with its exact rank distribution `0^1 3^{605} 4^{1098} 5^{344}`, proving
`11 ≤ \kappa_{\mathbb{F}_2}(\mathcal{E}, 3)`, and the two smaller MFD codes for `E_4` and `E_5`
from Remark 8 (showing that `E_4` and `E_5` satisfy the Etzion--Silberstein conjecture over
`\mathbb{F}_2`).

All rank distributions are verified inside the Lean kernel using a certified bit-packed Gaussian
elimination routine `binRankAux` proved equal to `Matrix.rank` over `ZMod 2`, under standard Lean
axioms only.

## Main declarations

* `Papers.arxiv_2608_08478.matOfColMasks`: bit-packed column-mask decoder for binary matrices.
* `Papers.arxiv_2608_08478.binRank`: certified bit-packed binary matrix rank equal to
  `Matrix.rank`.
* `Papers.arxiv_2608_08478.genE11`, `Papers.arxiv_2608_08478.codeE11`,
  `Papers.arxiv_2608_08478.card_rank_codeE11_eq`,
  `Papers.arxiv_2608_08478.isRectFerrersCode_codeE11`,
  `Papers.arxiv_2608_08478.eleven_le_kappa_diagramE`: the `[\mathcal{E}, 11, 3]` code of
  Section 6.
* `Papers.arxiv_2608_08478.genE4`, `Papers.arxiv_2608_08478.codeE4`,
  `Papers.arxiv_2608_08478.kappa_diagramE4_eq_two`,
  `Papers.arxiv_2608_08478.etzionSilbersteinConjectureFor_diagramE4`: the `[E_4, 2, 3]` MFD
  code of Remark 8.
* `Papers.arxiv_2608_08478.genE5`, `Papers.arxiv_2608_08478.codeE5`,
  `Papers.arxiv_2608_08478.card_rank_codeE5_eq`,
  `Papers.arxiv_2608_08478.kappa_diagramE5_eq_six`,
  `Papers.arxiv_2608_08478.etzionSilbersteinConjectureFor_diagramE5`: the `[E_5, 6, 3]` MFD
  code of Remark 8.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`):
  Section 6 (lines 359--386) and Remark 8 (lines 407--420).
* `anc/e6_dim11_certificate.json` and
  `anc/e5_dim6_certificate.json`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08478

/-! ### 1. Bit-Packed Column Decoder and Certified Binary Rank -/

/-- Decode a column bitmask `x` into a binary column vector of length `m`, with bit `0` as the
top entry (row `0`). -/
def vecOfMask (m : ℕ) (x : ℕ) : Fin m → ZMod 2 :=
  fun i ↦ if (x >>> i.val) &&& 1 = 1 then 1 else 0

/-- Entry evaluation of `vecOfMask`. -/
@[simp] lemma vecOfMask_apply (m x : ℕ) (i : Fin m) :
    vecOfMask m x i = if (x >>> i.val) &&& 1 = 1 then 1 else 0 := by rfl

/-- `vecOfMask` sends `0` to the zero vector. -/
@[simp] lemma vecOfMask_zero (m : ℕ) : vecOfMask m 0 = 0 := by
  ext i; simp [vecOfMask_apply]

/-- `vecOfMask` converts bitwise XOR into vector addition over `ZMod 2`. -/
theorem vecOfMask_xor (m a b : ℕ) :
    vecOfMask m (a ^^^ b) = vecOfMask m a + vecOfMask m b := by
  ext i
  simp only [vecOfMask_apply, Pi.add_apply]
  have hbit : ((a ^^^ b) >>> i.val) &&& 1 =
      (((a >>> i.val) &&& 1) ^^^ ((b >>> i.val) &&& 1)) := by
    rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  rw [hbit]
  have ha : (a >>> i.val) &&& 1 < 2 := by
    have := Nat.and_le_right (n := a >>> i.val) (m := 1); omega
  have hb : (b >>> i.val) &&& 1 < 2 := by
    have := Nat.and_le_right (n := b >>> i.val) (m := 1); omega
  interval_cases ((a >>> i.val) &&& 1) <;>
    interval_cases ((b >>> i.val) &&& 1) <;> decide

/-- Decode an `n`-tuple of column bitmasks into an `m × n` binary matrix, with bit `0` as the
top row. -/
def matOfColMasks {m n : ℕ} (cols : Fin n → ℕ) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if (cols j >>> i.val) &&& 1 = 1 then 1 else 0

/-- Entry evaluation of `matOfColMasks`. -/
@[simp] lemma matOfColMasks_apply {m n : ℕ} (cols : Fin n → ℕ) (i : Fin m) (j : Fin n) :
    matOfColMasks cols i j = if (cols j >>> i.val) &&& 1 = 1 then 1 else 0 := by rfl

/-- `matOfColMasks` sends the zero tuple to the zero matrix. -/
@[simp] lemma matOfColMasks_zero {m n : ℕ} :
    matOfColMasks (m := m) (n := n) (fun _ ↦ 0) = 0 := by
  ext i j; simp

/-- `matOfColMasks` converts pointwise XOR into matrix addition over `ZMod 2`. -/
theorem matOfColMasks_xor {m n : ℕ} (a b : Fin n → ℕ) :
    matOfColMasks (m := m) (fun j ↦ a j ^^^ b j) = matOfColMasks a + matOfColMasks b := by
  ext i j
  have h := congr_fun (vecOfMask_xor m (a j) (b j)) i
  simpa [vecOfMask_apply, matOfColMasks_apply] using h

/-- If `cols j < 2 ^ h`, then `matOfColMasks cols` vanishes in column `j` at all rows `i ≥ h`. -/
lemma matOfColMasks_eq_zero_of_lt_two_pow {m n : ℕ} (cols : Fin n → ℕ) {i : Fin m} {j : Fin n}
    {h : ℕ} (hlt : cols j < 2 ^ h) (hi : h ≤ i.val) :
    matOfColMasks cols i j = 0 := by
  rw [matOfColMasks_apply]
  have hlt' : cols j < 2 ^ i.val := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hi)
  have hdiv : cols j >>> i.val = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hlt'
  simp [hdiv]

/-- Gaussian elimination on a list of column bitmasks over the bottom `k` bits (`0, ..., k - 1`),
returning the dimension of their `\mathbb{F}_2`-span in `Fin k → ZMod 2`. -/
def binRankAux : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | k + 1, L =>
    match L.find? (fun x ↦ ((x >>> k) &&& 1) == 1) with
    | none => binRankAux k L
    | some p =>
      1 + binRankAux k (L.map fun x ↦ if ((x >>> k) &&& 1) == 1 then x ^^^ p else x)

/-- Certified bit-packed rank of a column-mask matrix `matOfColMasks (m := m) cols`. -/
def binRank (m : ℕ) {n : ℕ} (cols : Fin n → ℕ) : ℕ :=
  binRankAux m (List.ofFn cols)

/-- Unfolding characterization of `binRank`. -/
lemma binRank_def (m : ℕ) {n : ℕ} (cols : Fin n → ℕ) :
    binRank m cols = binRankAux m (List.ofFn cols) := by rfl

private lemma binRankAux_eq_finrank_span :
    ∀ (k : ℕ) (L : List ℕ),
      binRankAux k L =
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ((fun x ↦ vecOfMask k x) '' {x | x ∈ L}))
  | 0, L => by
    simp only [binRankAux]
    symm
    exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
  | k + 1, L => by
    let S : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) :=
      Submodule.span (ZMod 2) ((fun x ↦ vecOfMask (k + 1) x) '' {x | x ∈ L})
    let π : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
      { toFun := fun v i ↦ v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let φ : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      LinearMap.proj ⟨k, Nat.lt_succ_self k⟩
    have hπ_vec : ∀ x : ℕ, π (vecOfMask (k + 1) x) = vecOfMask k x := fun _ ↦ rfl
    have hφ_vec : ∀ x : ℕ, φ (vecOfMask (k + 1) x) = if (x >>> k) &&& 1 = 1 then 1 else 0 :=
      fun _ ↦ rfl
    have hπ_inj_of_ker : ∀ T : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2),
        T ≤ LinearMap.ker φ →
          Module.finrank (ZMod 2) T = Module.finrank (ZMod 2) (T.map π) := by
      intro T hT
      let f : T →ₗ[ZMod 2] (Fin k → ZMod 2) := π.domRestrict T
      have hf_inj : Function.Injective f := by
        intro ⟨u, hu⟩ ⟨v, hv⟩ huv
        apply Subtype.ext
        ext i
        by_cases hi : i.val < k
        · exact congr_fun huv ⟨i.val, hi⟩
        · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
          rw [hik]
          have hu0 : φ u = 0 := hT hu
          have hv0 : φ v = 0 := hT hv
          exact hu0.trans hv0.symm
      have hrange : LinearMap.range f = T.map π := by
        ext w
        simp [f, Submodule.mem_map]
      rw [← hrange]
      exact (LinearEquiv.ofInjective f hf_inj).finrank_eq
    have hspan_map : ∀ M : List ℕ,
        (Submodule.span (ZMod 2) ((fun x ↦ vecOfMask (k + 1) x) '' {x | x ∈ M})).map π =
          Submodule.span (ZMod 2) ((fun x ↦ vecOfMask k x) '' {x | x ∈ M}) := by
      intro M
      rw [Submodule.map_span, ← Set.image_comp]
      rfl
    simp only [binRankAux]
    cases hfind : L.find? (fun x ↦ ((x >>> k) &&& 1) == 1) with
    | none =>
      dsimp only
      have hS_ker : S ≤ LinearMap.ker φ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, rfl⟩
        have hfalse := List.find?_eq_none.mp hfind x hx
        have hne : (x >>> k) &&& 1 ≠ 1 := by simpa using hfalse
        change φ (vecOfMask (k + 1) x) = 0
        rw [hφ_vec]
        simp only [hne, ↓reduceIte]
      rw [binRankAux_eq_finrank_span k L, ← hspan_map L]
      exact (hπ_inj_of_ker S hS_ker).symm
    | some p =>
      dsimp only
      have hp_mem : p ∈ L := List.mem_of_find?_eq_some hfind
      have hp_bit : (p >>> k) &&& 1 = 1 := by
        simpa using List.find?_some hfind
      let vp : Fin (k + 1) → ZMod 2 := vecOfMask (k + 1) p
      have hvp_mem : vp ∈ S := Submodule.subset_span ⟨p, hp_mem, rfl⟩
      have hφ_vp : φ vp = 1 := by simp [vp, hφ_vec, hp_bit]
      let L' := L.map fun x ↦ if ((x >>> k) &&& 1) == 1 then x ^^^ p else x
      let S' : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) :=
        Submodule.span (ZMod 2) ((fun x ↦ vecOfMask (k + 1) x) '' {x | x ∈ L'})
      have hS'_ker : S' ≤ LinearMap.ker φ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
        change φ (vecOfMask (k + 1) _) = 0
        by_cases hx : (x >>> k) &&& 1 = 1
        · simp only [hx, beq_self_eq_true, ↓reduceIte, vecOfMask_xor, map_add, hφ_vec, hp_bit]
          decide
        · simp only [beq_iff_eq, hx, ↓reduceIte, hφ_vec]
      have hS'_le_S : S' ≤ S := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases List.mem_map.mp hy with ⟨x, hxL, rfl⟩
        by_cases hx : (x >>> k) &&& 1 = 1
        · simp only [hx, beq_self_eq_true, ↓reduceIte, vecOfMask_xor]
          exact S.add_mem (Submodule.subset_span ⟨x, hxL, rfl⟩) hvp_mem
        · simp only [beq_iff_eq, hx, ↓reduceIte]
          exact Submodule.subset_span ⟨x, hxL, rfl⟩
      have hS_le : S ≤ S' ⊔ Submodule.span (ZMod 2) {vp} := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hxL, rfl⟩
        dsimp only
        by_cases hx : (x >>> k) &&& 1 = 1
        · have hx' : x ^^^ p ∈ L' :=
            List.mem_map.mpr ⟨x, hxL, by simp only [beq_iff_eq, hx, ↓reduceIte]⟩
          have hmem' : vecOfMask (k + 1) (x ^^^ p) ∈ S' :=
            Submodule.subset_span ⟨x ^^^ p, hx', rfl⟩
          have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
          have heq : vecOfMask (k + 1) x = vecOfMask (k + 1) (x ^^^ p) + vp := by
            rw [vecOfMask_xor, add_assoc]
            have h2 : vp + vp = 0 := by ext i; exact htwo (vp i)
            rw [h2, add_zero]
          rw [heq]
          exact Submodule.add_mem_sup hmem' (Submodule.subset_span (Set.mem_singleton vp))
        · have hx' : x ∈ L' :=
            List.mem_map.mpr ⟨x, hxL, by simp only [beq_iff_eq, hx, ↓reduceIte]⟩
          exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx', rfl⟩)
      have hker_eq : (φ.domRestrict S).ker = S'.comap S.subtype := by
        ext ⟨w, hw⟩
        simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
          Submodule.coe_subtype]
        constructor
        · intro hφw
          rcases Submodule.mem_sup.mp (hS_le hw) with ⟨u, hu, v, hv, rfl⟩
          rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
          have hu0 : φ u = 0 := hS'_ker hu
          have hc : c = 0 := by
            have := hφw
            simp only [map_add, map_smul, hu0, zero_add, hφ_vp, smul_eq_mul, mul_one] at this
            exact this
          simpa [hc] using hu
        · intro hw'
          exact hS'_ker hw'
      have hrange_eq : LinearMap.range (φ.domRestrict S) = ⊤ := by
        rw [eq_top_iff]
        intro c _
        exact ⟨⟨c • vp, S.smul_mem c hvp_mem⟩, by simp [hφ_vp]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict S)
      have hfin_range : Module.finrank (ZMod 2) (LinearMap.range (φ.domRestrict S)) = 1 := by
        rw [hrange_eq, finrank_top, Module.finrank_self]
      have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker (φ.domRestrict S)) =
          Module.finrank (ZMod 2) S' := by
        rw [hker_eq]
        let e : S'.comap S.subtype ≃ₗ[ZMod 2] S' :=
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            invFun := fun y ↦ ⟨⟨y.1, hS'_le_S y.2⟩, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact e.finrank_eq
      rw [hfin_range, hfin_ker] at hrn
      change 1 + binRankAux k L' = Module.finrank (ZMod 2) S
      rw [binRankAux_eq_finrank_span k L', ← hspan_map L', ← hπ_inj_of_ker S' hS'_ker]
      exact hrn

/-- Certified equality between bit-packed Gaussian elimination `binRank` and `Matrix.rank`. -/
theorem binRank_eq_rank {m n : ℕ} (cols : Fin n → ℕ) :
    binRank m cols = (matOfColMasks (m := m) cols).rank := by
  rw [binRank_def, binRankAux_eq_finrank_span, Matrix.rank]
  have hset : ((fun x ↦ vecOfMask m x) '' {x | x ∈ List.ofFn cols}) =
      Set.range (fun j : Fin n ↦ vecOfMask m (cols j)) := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩,
      by rintro ⟨j, rfl⟩; exact ⟨cols j, ⟨j, rfl⟩, rfl⟩⟩
  have hsub : Submodule.span (ZMod 2) ((fun x ↦ vecOfMask m x) '' {x | x ∈ List.ofFn cols}) =
      LinearMap.range (matOfColMasks (m := m) cols).mulVecLin := by
    rw [hset]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j (1 : ZMod 2), ?_⟩
      ext i
      change ∑ x : Fin n,
          matOfColMasks (m := m) cols i x * (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) x =
        vecOfMask m (cols j) i
      rw [Finset.sum_eq_single j]
      · simp [matOfColMasks_apply, vecOfMask_apply]
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · rintro _ ⟨x, rfl⟩
      have hmul : (matOfColMasks (m := m) cols).mulVec x =
          ∑ j : Fin n, x j • vecOfMask m (cols j) := by
        ext i
        simp [Matrix.mulVec, dotProduct, matOfColMasks_apply, vecOfMask_apply, mul_comm]
      change (matOfColMasks (m := m) cols).mulVec x ∈ _
      rw [hmul]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hsub]

/-! ### 2. Certified Rank-Distribution Counter -/

/-- Six-bin rank histogram for binary matrices with at most `5` rows. -/
structure RankCounts where
  /-- Number of rank-`0` matrices. -/
  c0 : ℕ
  /-- Number of rank-`1` matrices. -/
  c1 : ℕ
  /-- Number of rank-`2` matrices. -/
  c2 : ℕ
  /-- Number of rank-`3` matrices. -/
  c3 : ℕ
  /-- Number of rank-`4` matrices. -/
  c4 : ℕ
  /-- Number of rank-`5` matrices. -/
  c5 : ℕ
  deriving DecidableEq

/-- Singleton rank histogram with count `1` in bin `r` (for `r ≤ 5`). -/
def RankCounts.singleton (r : ℕ) : RankCounts :=
  match r with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1⟩
  | _ => ⟨0, 0, 0, 0, 0, 0⟩

/-- Coordinatewise sum of two `RankCounts` histograms. -/
def RankCounts.add (a b : RankCounts) : RankCounts :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

/-- Read bin `r` of a `RankCounts` histogram (`0` for `r > 5`). -/
def RankCounts.get (rc : RankCounts) (r : ℕ) : ℕ :=
  match r with
  | 0 => rc.c0
  | 1 => rc.c1
  | 2 => rc.c2
  | 3 => rc.c3
  | 4 => rc.c4
  | 5 => rc.c5
  | _ => 0

private lemma RankCounts.get_singleton (a r : ℕ) (ha : a ≤ 5) :
    (RankCounts.singleton a).get r = if a = r then 1 else 0 := by
  interval_cases a <;> rcases r with _ | _ | _ | _ | _ | _ | r <;>
    simp [RankCounts.singleton, RankCounts.get]

private lemma RankCounts.get_add (a b : RankCounts) (r : ℕ) :
    (a.add b).get r = a.get r + b.get r := by
  rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl

private lemma binRankAux_le : ∀ (k : ℕ) (L : List ℕ), binRankAux k L ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, L => by
    simp only [binRankAux]
    cases L.find? (fun x ↦ ((x >>> k) &&& 1) == 1) with
    | none => dsimp only; exact Nat.le_succ_of_le (binRankAux_le k L)
    | some p => dsimp only; rw [Nat.add_comm]; exact Nat.succ_le_succ (binRankAux_le k _)

/-- Balanced binary-tree traversal of all binary linear combinations of a list of generator
column-mask lists, returning the exact rank histogram (recursion depth equals list length). -/
def countRanksList (m : ℕ) : List (List ℕ) → List ℕ → RankCounts
  | [], acc => RankCounts.singleton (binRankAux m acc)
  | g :: gs, acc =>
    (countRanksList m gs acc).add (countRanksList m gs (List.zipWith (· ^^^ ·) acc g))

private lemma list_zipWith_ofFn {n : ℕ} (a b : Fin n → ℕ) :
    List.zipWith (· ^^^ ·) (List.ofFn a) (List.ofFn b) = List.ofFn (fun j ↦ a j ^^^ b j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private lemma countRanksList_get {m n : ℕ} (hm : m ≤ 5) (r : ℕ) :
    ∀ (k : ℕ) (gens : Fin k → Fin n → ℕ) (acc : Fin n → ℕ),
      (countRanksList m (List.ofFn fun i ↦ List.ofFn (gens i)) (List.ofFn acc)).get r =
        (Finset.univ.filter (fun c : Fin k → ZMod 2 ↦
          (matOfColMasks (m := m) acc +
            ∑ i : Fin k, c i • matOfColMasks (m := m) (gens i)).rank = r)).card
  | 0, gens, acc => by
    simp only [List.ofFn_zero, countRanksList]
    have hle : binRankAux m (List.ofFn acc) ≤ 5 :=
      le_trans (binRankAux_le m _) hm
    rw [RankCounts.get_singleton _ r hle]
    have hbr : binRankAux m (List.ofFn acc) = (matOfColMasks (m := m) acc).rank :=
      binRank_eq_rank acc
    rw [hbr]
    have huniv : (Finset.univ : Finset (Fin 0 → ZMod 2)) = {0} := by
      ext c
      rw [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim c 0, fun _ ↦ Finset.mem_univ c⟩
    rw [huniv, Finset.filter_singleton]
    simp only [Fin.sum_univ_zero, add_zero]
    split_ifs <;> simp
  | k + 1, gens, acc => by
    rw [List.ofFn_succ, countRanksList, RankCounts.get_add]
    let tailGens : Fin k → Fin n → ℕ := fun i ↦ gens i.succ
    have h1 := countRanksList_get hm r k tailGens acc
    rw [list_zipWith_ofFn]
    have h2 := countRanksList_get hm r k tailGens (fun j ↦ acc j ^^^ gens 0 j)
    rw [h1, h2]
    let S := Finset.univ.filter (fun c : Fin (k + 1) → ZMod 2 ↦
      (matOfColMasks (m := m) acc +
        ∑ i : Fin (k + 1), c i • matOfColMasks (m := m) (gens i)).rank = r)
    let S0 := S.filter (fun c ↦ c 0 = 0)
    let S1 := S.filter (fun c ↦ c 0 = 1)
    have hdisj : Disjoint S0 S1 :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by rw [h0] at h1; exact zero_ne_one h1
    have htwo : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hunion : S = S0 ∪ S1 := by
      ext c
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hc
        rcases htwo (c 0) with h | h
        · exact Or.inl ⟨hc, h⟩
        · exact Or.inr ⟨hc, h⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    rw [show S.card = S0.card + S1.card from by rw [hunion, Finset.card_union_of_disjoint hdisj]]
    congr 1
    · refine Finset.card_bij (fun c _ ↦ Fin.cons (0 : ZMod 2) c) ?_ ?_ ?_
      · intro c hc
        have hcr := (Finset.mem_filter.mp hc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [Fin.sum_univ_succ]
        simpa [tailGens] using hcr
      · intro c₁ _ c₂ _ heq
        ext i
        simpa using congr_fun heq i.succ
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcS, hc0⟩
        have hcr := (Finset.mem_filter.mp hcS).2
        refine ⟨fun i ↦ c i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Fin.sum_univ_succ, hc0] at hcr
          simpa [tailGens] using hcr
        · ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact hc0.symm
    · refine Finset.card_bij (fun c _ ↦ Fin.cons (1 : ZMod 2) c) ?_ ?_ ?_
      · intro c hc
        have hcr := (Finset.mem_filter.mp hc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [Fin.sum_univ_succ]
        rw [matOfColMasks_xor, add_assoc] at hcr
        simpa [tailGens] using hcr
      · intro c₁ _ c₂ _ heq
        ext i
        simpa using congr_fun heq i.succ
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcS, hc1⟩
        have hcr := (Finset.mem_filter.mp hcS).2
        refine ⟨fun i ↦ c i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Fin.sum_univ_succ, hc1, one_smul] at hcr
          rw [matOfColMasks_xor, add_assoc]
          exact hcr
        · ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact hc1.symm

/-- Certified rank-distribution theorem: for `m ≤ 5`, `countRanksList` computes the exact
number of coefficient vectors `c : Fin k → ZMod 2` whose linear combination has rank `r`. -/
theorem countRanksList_eq_card {m n k : ℕ} (hm : m ≤ 5) (gens : Fin k → Fin n → ℕ) (r : ℕ) :
    (countRanksList m (List.ofFn fun i ↦ List.ofFn (gens i))
      (List.replicate n 0)).get r =
      (Finset.univ.filter (fun c : Fin k → ZMod 2 ↦
        (∑ i : Fin k, c i • matOfColMasks (m := m) (gens i)).rank = r)).card := by
  have hrep : List.replicate n 0 = List.ofFn (fun _ : Fin n ↦ 0) := by
    apply List.ext_getElem <;> simp
  rw [hrep, countRanksList_get hm r k gens (fun _ ↦ 0)]
  simp [matOfColMasks_zero]

private lemma linearIndependent_of_rankZero_card_eq_one {m n k : ℕ}
    (gen : Fin k → Matrix (Fin m) (Fin n) (ZMod 2))
    (h0 : (Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 0)).card = 1) :
    LinearIndependent (ZMod 2) gen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmem0 : (0 : Fin k → ZMod 2) ∈
      Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 0) := by
    simp
  have hmemc : c ∈
      Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 0) := by
    simp [hc]
  rcases Finset.card_eq_one.mp h0 with ⟨u, hu⟩
  rw [hu, Finset.mem_singleton] at hmem0 hmemc
  have hceq : c = 0 := hmemc.trans hmem0.symm
  intro i
  simp [hceq]

private lemma min_rank_three_of_counts {m n k : ℕ}
    (gen : Fin k → Matrix (Fin m) (Fin n) (ZMod 2))
    (h0 : (Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 0)).card = 1)
    (h1 : (Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 1)).card = 0)
    (h2 : (Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 2)).card = 0) :
    ∀ A ∈ Submodule.span (ZMod 2) (Set.range gen), A ≠ 0 → 3 ≤ A.rank := by
  intro A hA hAne
  rw [Submodule.mem_span_range_iff_exists_fun] at hA
  rcases hA with ⟨c, rfl⟩
  have hcne : c ≠ 0 := fun h ↦ hAne (by simp [h])
  have hr0 : (∑ i, c i • gen i).rank ≠ 0 := by
    intro hr
    have hmem0 : (0 : Fin k → ZMod 2) ∈
        Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 0) := by simp
    have hmemc : c ∈
        Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 0) := by simp [hr]
    rcases Finset.card_eq_one.mp h0 with ⟨u, hu⟩
    rw [hu, Finset.mem_singleton] at hmem0 hmemc
    exact hcne (hmemc.trans hmem0.symm)
  have hr1 : (∑ i, c i • gen i).rank ≠ 1 := by
    intro hr
    have hmemc : c ∈
        Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 1) := by simp [hr]
    rw [Finset.card_eq_zero.mp h1] at hmemc
    exact Finset.notMem_empty _ hmemc
  have hr2 : (∑ i, c i • gen i).rank ≠ 2 := by
    intro hr
    have hmemc : c ∈
        Finset.univ.filter (fun c : Fin k → ZMod 2 ↦ (∑ i, c i • gen i).rank = 2) := by simp [hr]
    rw [Finset.card_eq_zero.mp h2] at hmemc
    exact Finset.notMem_empty _ hmemc
  omega

/-! ### 3. Section 6 Explicit `[\mathcal{E}, 11, 3]` Binary Code -/

/-- Column bitmasks of the eleven `5 × 6` generators of the binary `[\mathcal{E}, 11, 3]` code. -/
def genE11Masks : Fin 11 → Fin 6 → ℕ :=
  ![![1, 0, 8, 21, 0, 0],
    ![2, 0, 16, 15, 0, 0],
    ![4, 0, 5, 30, 0, 0],
    ![8, 0, 10, 25, 0, 0],
    ![16, 0, 20, 23, 0, 0],
    ![0, 1, 6, 28, 0, 0],
    ![0, 2, 12, 29, 0, 0],
    ![0, 4, 24, 31, 0, 0],
    ![0, 8, 21, 27, 0, 0],
    ![0, 16, 15, 19, 0, 0],
    ![0, 0, 11, 6, 0, 1]]

/-- The eleven `5 × 6` binary generator matrices for `\mathcal{E}`. -/
def genE11 (i : Fin 11) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  matOfColMasks (genE11Masks i)

/-- The explicit 11-dimensional binary code supported on `\mathcal{E}`. -/
def codeE11 : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range genE11)

/-- Unfolding characterization of `codeE11`. -/
lemma codeE11_def : codeE11 = Submodule.span (ZMod 2) (Set.range genE11) := by rfl

/-- Each generator `genE11 i` belongs to `codeE11`. -/
lemma genE11_mem_codeE11 (i : Fin 11) : genE11 i ∈ codeE11 :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Kernel verification of the exact rank histogram `0^1 3^{605} 4^{1098} 5^{344}` for `codeE11`. -/
private theorem countRanksList_genE11 :
    countRanksList 5 (List.ofFn fun i ↦ List.ofFn (genE11Masks i)) (List.replicate 6 0) =
      ⟨1, 0, 0, 605, 1098, 344⟩ := by
  rfl

/-- Exact rank distribution of `codeE11`: `0^1 3^{605} 4^{1098} 5^{344}`. -/
theorem card_rank_codeE11_eq (r : ℕ) :
    (Finset.univ.filter (fun c : Fin 11 → ZMod 2 ↦ (∑ i, c i • genE11 i).rank = r)).card =
      if r = 0 then 1 else if r = 3 then 605 else if r = 4 then 1098
      else if r = 5 then 344 else 0 := by
  have h := (countRanksList_eq_card (m := 5) (by omega) genE11Masks r).symm
  rw [countRanksList_genE11] at h
  change (Finset.univ.filter (fun c : Fin 11 → ZMod 2 ↦
    (∑ i, c i • matOfColMasks (m := 5) (genE11Masks i)).rank = r)).card = _
  rw [h]
  rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl

/-- The eleven generators `genE11` are `\mathbb{F}_2`-linearly independent. -/
theorem linearIndependent_genE11 : LinearIndependent (ZMod 2) genE11 :=
  linearIndependent_of_rankZero_card_eq_one genE11 (by simpa using card_rank_codeE11_eq 0)

/-- Each generator `genE11 i` is supported on `diagramE`. -/
lemma genE11_mem_matrixSpace (i : Fin 11) : genE11 i ∈ diagramE.matrixSpace (ZMod 2) := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff_colHeight]
  intro r c hr
  rw [colHeight_diagramE] at hr
  have hlt : genE11Masks i c < 2 ^ ((![5, 5, 5, 5, 1, 1] : Fin 6 → ℕ) c) := by
    fin_cases i <;> fin_cases c <;> decide
  exact matOfColMasks_eq_zero_of_lt_two_pow (genE11Masks i) hlt hr

/-- `codeE11` is a binary `[\mathcal{E}, 11, 3]` Ferrers-diagram rank-metric code. -/
theorem isRectFerrersCode_codeE11 : IsRectFerrersCode (ZMod 2) diagramE 11 3 codeE11 := by
  rw [isRectFerrersCode_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact genE11_mem_matrixSpace i
  · rw [codeE11, finrank_span_eq_card linearIndependent_genE11, Fintype.card_fin]
  · exact min_rank_three_of_counts genE11
      (by simpa using card_rank_codeE11_eq 0)
      (by simpa using card_rank_codeE11_eq 1)
      (by simpa using card_rank_codeE11_eq 2)

/-- Lower bound `11 ≤ \kappa_{\mathbb{F}_2}(\mathcal{E}, 3)`. -/
theorem eleven_le_kappa_diagramE : 11 ≤ kappa (ZMod 2) diagramE 3 :=
  le_kappa_of_isRectFerrersCode isRectFerrersCode_codeE11

/-! ### 4. Minimality Within the Family (`E_4` and `E_5`) -/

/-- Column bitmasks of the two `3 × 4` generators of the `[E_4, 2, 3]` code. -/
def genE4Masks : Fin 2 → Fin 4 → ℕ :=
  ![![4, 7, 1, 0],
    ![2, 5, 1, 1]]

/-- The two `3 × 4` binary generator matrices for `E_4`. -/
def genE4 (i : Fin 2) : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  matOfColMasks (genE4Masks i)

/-- Explicit matrix entries of the first generator of `codeE4`. -/
lemma genE4_zero_eq :
    genE4 0 = !![(0 : ZMod 2), 1, 1, 0; 0, 1, 0, 0; 1, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit matrix entries of the second generator of `codeE4`. -/
lemma genE4_one_eq :
    genE4 1 = !![(0 : ZMod 2), 1, 1, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The explicit binary `[E_4, 2, 3]` MFD code. -/
def codeE4 : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 4) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range genE4)

/-- Unfolding characterization of `codeE4`. -/
lemma codeE4_def : codeE4 = Submodule.span (ZMod 2) (Set.range genE4) := by rfl

private theorem countRanksList_genE4 :
    countRanksList 3 (List.ofFn fun i ↦ List.ofFn (genE4Masks i)) (List.replicate 4 0) =
      ⟨1, 0, 0, 3, 0, 0⟩ := by
  rfl

/-- Exact rank distribution of `codeE4`: `0^1 3^3`. -/
theorem card_rank_codeE4_eq (r : ℕ) :
    (Finset.univ.filter (fun c : Fin 2 → ZMod 2 ↦ (∑ i, c i • genE4 i).rank = r)).card =
      if r = 0 then 1 else if r = 3 then 3 else 0 := by
  have h := (countRanksList_eq_card (m := 3) (by omega) genE4Masks r).symm
  rw [countRanksList_genE4] at h
  change (Finset.univ.filter (fun c : Fin 2 → ZMod 2 ↦
    (∑ i, c i • matOfColMasks (m := 3) (genE4Masks i)).rank = r)).card = _
  rw [h]
  rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl

/-- `codeE4` is a binary `[E_4, 2, 3]` Ferrers-diagram rank-metric code. -/
theorem isRectFerrersCode_codeE4 : IsRectFerrersCode (ZMod 2) diagramE4 2 3 codeE4 := by
  have hli : LinearIndependent (ZMod 2) genE4 :=
    linearIndependent_of_rankZero_card_eq_one genE4 (by simpa using card_rank_codeE4_eq 0)
  rw [isRectFerrersCode_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change genE4 i ∈ diagramE4.matrixSpace (ZMod 2)
    rw [RectFerrersDiagram.mem_matrixSpace_iff_colHeight]
    intro r c hr
    rw [colHeight_diagramE4] at hr
    have hlt : genE4Masks i c < 2 ^ ((![3, 3, 1, 1] : Fin 4 → ℕ) c) := by
      fin_cases i <;> fin_cases c <;> decide
    exact matOfColMasks_eq_zero_of_lt_two_pow (genE4Masks i) hlt hr
  · rw [codeE4, finrank_span_eq_card hli, Fintype.card_fin]
  · exact min_rank_three_of_counts genE4
      (by simpa using card_rank_codeE4_eq 0)
      (by simpa using card_rank_codeE4_eq 1)
      (by simpa using card_rank_codeE4_eq 2)

/-- `\kappa_{\mathbb{F}_2}(E_4, 3) = 2`, attaining the Etzion--Silberstein bound. -/
theorem kappa_diagramE4_eq_two : kappa (ZMod 2) diagramE4 3 = 2 :=
  le_antisymm
    ((kappa_le_nuMin (ZMod 2) diagramE4 (by omega)).trans_eq nuMin_diagramE4)
    (le_kappa_of_isRectFerrersCode isRectFerrersCode_codeE4)

/-- The Etzion--Silberstein conjecture holds for `(E_4, 3)` over `\mathbb{F}_2`. -/
theorem etzionSilbersteinConjectureFor_diagramE4 :
    RankMetric.EtzionSilbersteinConjectureFor (ZMod 2) diagramE4.toSquare 3 := by
  rw [etzionSilbersteinConjectureFor_toSquare_iff diagramE4 (by omega)]
  exact ⟨codeE4, by rw [isRectMFDCode_iff, nuMin_diagramE4]; exact isRectFerrersCode_codeE4⟩

/-- Column bitmasks of the six `4 × 5` generators of the `[E_5, 6, 3]` code. -/
def genE5Masks : Fin 6 → Fin 5 → ℕ :=
  ![![3, 2, 8, 0, 0],
    ![0, 8, 2, 1, 0],
    ![8, 2, 0, 1, 1],
    ![1, 2, 6, 1, 0],
    ![3, 7, 0, 0, 1],
    ![5, 1, 3, 0, 0]]

/-- The six `4 × 5` binary generator matrices for `E_5`. -/
def genE5 (i : Fin 6) : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  matOfColMasks (genE5Masks i)

/-- The explicit binary `[E_5, 6, 3]` MFD code. -/
def codeE5 : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 5) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range genE5)

/-- Unfolding characterization of `codeE5`. -/
lemma codeE5_def : codeE5 = Submodule.span (ZMod 2) (Set.range genE5) := by rfl

private theorem countRanksList_genE5 :
    countRanksList 4 (List.ofFn fun i ↦ List.ofFn (genE5Masks i)) (List.replicate 5 0) =
      ⟨1, 0, 0, 57, 6, 0⟩ := by
  rfl

/-- Exact rank distribution of `codeE5`: `0^1 3^{57} 4^6`. -/
theorem card_rank_codeE5_eq (r : ℕ) :
    (Finset.univ.filter (fun c : Fin 6 → ZMod 2 ↦ (∑ i, c i • genE5 i).rank = r)).card =
      if r = 0 then 1 else if r = 3 then 57 else if r = 4 then 6 else 0 := by
  have h := (countRanksList_eq_card (m := 4) (by omega) genE5Masks r).symm
  rw [countRanksList_genE5] at h
  change (Finset.univ.filter (fun c : Fin 6 → ZMod 2 ↦
    (∑ i, c i • matOfColMasks (m := 4) (genE5Masks i)).rank = r)).card = _
  rw [h]
  rcases r with _ | _ | _ | _ | _ | _ | r <;> rfl

/-- `codeE5` is a binary `[E_5, 6, 3]` Ferrers-diagram rank-metric code. -/
theorem isRectFerrersCode_codeE5 : IsRectFerrersCode (ZMod 2) diagramE5 6 3 codeE5 := by
  have hli : LinearIndependent (ZMod 2) genE5 :=
    linearIndependent_of_rankZero_card_eq_one genE5 (by simpa using card_rank_codeE5_eq 0)
  rw [isRectFerrersCode_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change genE5 i ∈ diagramE5.matrixSpace (ZMod 2)
    rw [RectFerrersDiagram.mem_matrixSpace_iff_colHeight]
    intro r c hr
    rw [colHeight_diagramE5] at hr
    have hlt : genE5Masks i c < 2 ^ ((![4, 4, 4, 1, 1] : Fin 5 → ℕ) c) := by
      fin_cases i <;> fin_cases c <;> decide
    exact matOfColMasks_eq_zero_of_lt_two_pow (genE5Masks i) hlt hr
  · rw [codeE5, finrank_span_eq_card hli, Fintype.card_fin]
  · exact min_rank_three_of_counts genE5
      (by simpa using card_rank_codeE5_eq 0)
      (by simpa using card_rank_codeE5_eq 1)
      (by simpa using card_rank_codeE5_eq 2)

/-- `\kappa_{\mathbb{F}_2}(E_5, 3) = 6`, attaining the Etzion--Silberstein bound. -/
theorem kappa_diagramE5_eq_six : kappa (ZMod 2) diagramE5 3 = 6 :=
  le_antisymm
    ((kappa_le_nuMin (ZMod 2) diagramE5 (by omega)).trans_eq nuMin_diagramE5)
    (le_kappa_of_isRectFerrersCode isRectFerrersCode_codeE5)

/-- The Etzion--Silberstein conjecture holds for `(E_5, 3)` over `\mathbb{F}_2`. -/
theorem etzionSilbersteinConjectureFor_diagramE5 :
    RankMetric.EtzionSilbersteinConjectureFor (ZMod 2) diagramE5.toSquare 3 := by
  rw [etzionSilbersteinConjectureFor_toSquare_iff diagramE5 (by omega)]
  exact ⟨codeE5, by rw [isRectMFDCode_iff, nuMin_diagramE5]; exact isRectFerrersCode_codeE5⟩

end Papers.arxiv_2608_08478
