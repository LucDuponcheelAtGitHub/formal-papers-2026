module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González-Regadera, Raúl M. Falcón,
   María Dolores Frau, "Critical sets of Latin squares based on autoparatopisms",
   arXiv:2609.21532 (v1), https://arxiv.org/abs/2609.21532, DOI:
   https://doi.org/10.1007/s10623-026-01959-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.CriticalSetBounds
public import Papers.arxiv_2609_21532.Conjugacy
public import Papers.arxiv_2609_21532.Defs
import PaperLib.Combinatorics.LatinSquare.Interchange

/-!
# Power Invariance, Order Bounds, Entry Orbits, and Algorithm 1

Formalization of the Section 1 critical-set preliminaries and the Section 2 theory of paratopism
powers, bounds, $\Theta$-orbits of entries, and Algorithm 1 (`Sizes`) from `arXiv:2609.21532v1`
(*Critical sets of Latin squares based on autoparatopisms*), proved under standard Lean axioms
inside `namespace Papers.arxiv_2609_21532`:

- Bridge identities between trivial-paratopism `lcsTheta`/`lcsThetaOrder` and upstream
  `LatinSquare.lcs`/`LatinSquare.lcsOrder`, small-order evaluations (`Table 1`), Curran--van Rees's
  even-order bound `LatinSquare.scsOrder_two_mul_le`, and Nelder's Critical Set Conjecture links.
- Lemma 2.2: invariance of $\Theta$-completability and unique
  $\Theta$-completability under `actPartial Θ`.
- Proposition 2.3: invariance of `thetaCriticalSets Θ L` under
  `actPartial Θ` and `actPartial (Θ ^ k)`.
- Lemma 2.4: every $\Theta^k$-critical set of $L \in \mathcal{L}(\Theta)$
  contains a $\Theta$-critical set of $L$.
- Proposition 2.5 and trivial order evaluations (`n = 0, 1, 2`):
  $\mathrm{scs}_\Theta(L) \le \min_{0 \le k < o(\Theta)} \mathrm{scs}_{\Theta^k}(L)$,
  `scsTheta Θ L ≤ L.scs`, `n = 0`/`1`/`2` exact values `0`, `0`, and `1`, the `scsThetaOrder`
  comparisons (`fixedLatinSquares Θ` infimum, equal fixed-square loci, coprime powers,
  matching minimizers, `scsThetaOrder = 0`, `scsThetaOrder ≤ 1`, prime-order reduction), and the
  equivalence between Proposition 2.5's order-level inequality on `thetaHalf m` (`k = 0`) and
  `LatinSquare.EvenNelderCriticalSetConjecture`.
- Lemma 2.7: every $P \in \mathrm{CS}_\Theta(L)$ meets
  each $\Theta$-orbit in at most one entry, whence
  $\mathrm{scs}_\Theta(L) \le \mathrm{lcs}_\Theta(L) \le |\mathrm{Orb}_\Theta(L)|$.
- Algorithm 1: orbit-closure invariance of $\Theta$-critical sets and soundness
  and completeness of `alg1Sizes` on any orbit transversal `IsOrbitTransversal Θ L E`.

## Scope

In Proposition 2.5, the per-square bound
`scsTheta Θ L ≤ scsTheta (Θ ^ k) L` holds unconditionally for all `L ∈ fixedLatinSquares Θ`. The
source proof's deduction of the order-level inequality `scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)`
from Lemma 2.4 establishes `scsThetaOrder n Θ ≤ sInf ((scsTheta (Θ ^ k)) '' fixedLatinSquares Θ)`
(`scsThetaOrder_le_sInf_pow_image`) directly, because `fixedLatinSquares Θ` can be a proper subset
of `fixedLatinSquares (Θ ^ k)` (and the restricted infimum can strictly exceed
`scsThetaOrder n (Θ ^ k)`, as shown at `n = 4, k = 0` on class `c_{4.1.6}` in
`OrderFourBounds.lean`). Moreover, `prop25_orderLevel_thetaHalf_iff_evenNelder` and
`prop25_orderLevel_implies_evenNelder` prove that even the single `k = 0` specialization of the
unconditional order-level inequality to the fixed-point-free involution autotopism `thetaHalf m` on
`Fin (2 * m)` is equivalent to the open 1977 `LatinSquare.EvenNelderCriticalSetConjecture`. The
order-level inequality `scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)` is proved whenever
`fixedLatinSquares (Θ ^ k) = fixedLatinSquares Θ`, whenever `Nat.Coprime k (orderOf Θ)`, whenever
a minimizer for `Θ ^ k` lies in `fixedLatinSquares Θ`, whenever `scsThetaOrder n Θ ≤ 1`, whenever
`Nat.Prime (orderOf Θ)` with `scsThetaOrder n Θ ≤ scsThetaOrder n 1`, and unconditionally for
orders `n ≤ 2` (and `n ≤ 3` in `OrderFourBounds.lean`); no counterexample to the general
order-level inequality is known (verified for `n ≤ 4` exhaustively and across the tabulated
classes for `n ∈ {5, 6}`).

## Main declarations

- `Papers.arxiv_2609_21532.lcsTheta_one_eq_lcs`,
  `Papers.arxiv_2609_21532.lcsThetaOrder_one_eq_lcsOrder`.
- `Papers.arxiv_2609_21532.isThetaCompletableTo_actPartial_iff`,
  `Papers.arxiv_2609_21532.isUniquelyThetaCompletableTo_actPartial_iff`,
  `Papers.arxiv_2609_21532.isThetaCriticalSet_actPartial_iff`,
  `Papers.arxiv_2609_21532.actPartial_mem_thetaCriticalSets`.
- `Papers.arxiv_2609_21532.fixedLatinSquares_subset_pow`,
  `Papers.arxiv_2609_21532.exists_subset_thetaCriticalSets_of_pow`,
  `Papers.arxiv_2609_21532.scsTheta_le_scs`,
  `Papers.arxiv_2609_21532.scsTheta_le_scsTheta_pow`,
  `Papers.arxiv_2609_21532.scsTheta_le_sInf_pow`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_sInf_pow_image`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_inf'_pow_image`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_scsThetaOrder_pow_of_coprime`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_scsThetaOrder_pow_of_minimizer`,
  `Papers.arxiv_2609_21532.scsThetaOrder_eq_zero_of_pow`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_scsThetaOrder_pow_of_le_one`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_scsThetaOrder_pow_of_prime_order`,
  `Papers.arxiv_2609_21532.scsThetaOrder_le_scsThetaOrder_pow_of_le_two`,
  `Papers.arxiv_2609_21532.halfShift`, `Papers.arxiv_2609_21532.thetaHalf`,
  `Papers.arxiv_2609_21532.scsThetaOrder_two_mul_thetaHalf`,
  `Papers.arxiv_2609_21532.prop25_orderLevel_thetaHalf_iff_evenNelder`,
  `Papers.arxiv_2609_21532.prop25_orderLevel_implies_evenNelder`.
- `Papers.arxiv_2609_21532.scsTheta_fin_zero`, `Papers.arxiv_2609_21532.lcsTheta_fin_zero`,
  `Papers.arxiv_2609_21532.scsThetaOrder_fin_zero`,
  `Papers.arxiv_2609_21532.lcsThetaOrder_fin_zero`,
  `Papers.arxiv_2609_21532.scsTheta_fin_one`, `Papers.arxiv_2609_21532.lcsTheta_fin_one`,
  `Papers.arxiv_2609_21532.fixedLatinSquares_eq_univ_of_fin_two`,
  `Papers.arxiv_2609_21532.scsTheta_fin_two`, `Papers.arxiv_2609_21532.lcsTheta_fin_two`.
- `Papers.arxiv_2609_21532.injOn_entryOrbit_of_mem_thetaCriticalSets`,
  `Papers.arxiv_2609_21532.filledCellCount_le_ncard_entryOrbits_of_mem`,
  `Papers.arxiv_2609_21532.scsTheta_le_lcsTheta`,
  `Papers.arxiv_2609_21532.lcsTheta_le_ncard_entryOrbits`.
- `Papers.arxiv_2609_21532.IsOrbitTransversal`, `Papers.arxiv_2609_21532.alg1Sizes`,
  `Papers.arxiv_2609_21532.coe_alg1Sizes_eq_criticalSetSizeSpectrum`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`):
- Section 1 (Table 1, lines 76--92): `lcsTheta_one_eq_lcs`,
  `lcsThetaOrder_one_eq_lcsOrder`, `scsThetaOrder_one_le_three_eq`, `lcsThetaOrder_one_le_two_eq`,
  and links to `LatinSquare.scsOrder_two_mul_le`, `LatinSquare.NelderCriticalSetConjecture`.
- Lemma 2.2 (lines 128--132): `isThetaCompletableTo_actPartial_iff`,
  `isThetaCompletableTo_actPartial`, `isUniquelyThetaCompletableTo_actPartial_iff`,
  `isUniquelyThetaCompletableTo_actPartial`, `isThetaCompletable_actPartial_iff`,
  `isUniquelyThetaCompletable_actPartial_iff`.
- Proposition 2.3 (lines 134--137): `isThetaCriticalSet_actPartial_iff`,
  `mem_thetaCriticalSets_actPartial_iff`, `actPartial_mem_thetaCriticalSets`,
  `actPartial_pow_mem_thetaCriticalSets`.
- Lemma 2.4 (lines 143--147): `fixedLatinSquares_subset_pow`,
  `isUniquelyThetaCompletableTo_of_pow`, `exists_subset_thetaCriticalSets_of_pow`.
- Line 151 and Proposition 2.5 (lines 151--155): `scsTheta_le_scs`,
  `scsTheta_fin_zero`, `lcsTheta_fin_zero`, `scsThetaOrder_fin_zero`, `lcsThetaOrder_fin_zero`,
  `scsTheta_fin_one`, `lcsTheta_fin_one`, `scsThetaOrder_fin_one`, `lcsThetaOrder_fin_one`,
  `fixedLatinSquares_eq_univ_of_fin_two`, `scsTheta_fin_two`, `lcsTheta_fin_two`,
  `scsThetaOrder_fin_two`, `lcsThetaOrder_fin_two`, `scsTheta_le_scsTheta_pow`,
  `scsTheta_le_inf'_pow`, `scsTheta_le_sInf_pow`, `scsThetaOrder_le_sInf_pow_image`,
  `scsThetaOrder_le_inf'_pow_image`, `scsThetaOrder_le_scsThetaOrder_pow_of_fixed_eq`,
  `scsThetaOrder_le_scsThetaOrder_pow_of_coprime`,
  `scsThetaOrder_le_scsThetaOrder_pow_of_minimizer`,
  `scsThetaOrder_eq_zero_of_pow`, `scsThetaOrder_le_scsThetaOrder_pow_of_le_one`,
  `scsThetaOrder_le_scsThetaOrder_pow_of_prime_order`,
  `scsThetaOrder_le_scsThetaOrder_pow_of_le_two`, `halfShift`, `thetaHalf`,
  `backCirculant_mem_fixedLatinSquares_thetaHalf`, `sq_le_scsTheta_thetaHalf`,
  `scsThetaOrder_two_mul_thetaHalf`, `prop25_orderLevel_thetaHalf_iff_evenNelder`,
  `prop25_orderLevel_implies_evenNelder`,
  `scsThetaOrder_two_mul_thetaHalf_le_pow_of_evenNelder`.
- Lemma 2.7, eq. (4) (lines 173--177):
  `injOn_entryOrbit_of_mem_thetaCriticalSets`, `ncard_inter_entryOrbit_le_one`,
  `filledCellCount_le_ncard_entryOrbits_of_mem`, `scsTheta_le_lcsTheta`,
  `lcsTheta_le_ncard_entryOrbits`.
- Algorithm 1 (`Sizes`, lines 181--202): `IsOrbitTransversal`,
  `exists_isOrbitTransversal`, `card_eq_ncard_entryOrbits_of_isOrbitTransversal`, `alg1Sizes`,
  `alg1PosSizes`, `coe_alg1Sizes_eq_criticalSetSizeSpectrum`,
  `alg1PosSizes_eq_alg1Sizes_of_not_empty`.

## Formalization Notes

See `Papers/arxiv_2609_21532/OrderFourBounds.lean` and `README.md#formalization-notes`:
- Proposition 2.5 (lines 151--155) deduces `scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)` from
  Lemma 2.4, which only yields `scsThetaOrder_le_sInf_pow_image` /
  `scsThetaOrder_le_inf'_pow_image`; class `c_{4.1.6}` in `OrderFourBounds.lean`
  (`scsThetaOrder_lt_sInf_pow_image_theta416`) shows the restricted infimum can strictly exceed
  `scsThetaOrder n (Θ ^ k)`, and `prop25_orderLevel_thetaHalf_iff_evenNelder` /
  `prop25_orderLevel_implies_evenNelder` prove that the unconditional order-level claim at
  `k = 0` is equivalent on `thetaHalf m` to `LatinSquare.EvenNelderCriticalSetConjecture`.
- Line 151's claim that Table 1 (`scs(n)`) upper-bounds `scsTheta Θ L` fails at `n = 4` on
  `latinSquare4_1` (`scsOrder 4 ≤ 4 < 5 = scsTheta 1 latinSquare4_1`).
- Algorithm 1 (lines 181--202) starts its loop at `k = 1`, missing size `0` when
  `fixedLatinSquares Θ = {L}` (e.g. `n = 1` or class `c_{3.10}`); `alg1Sizes` includes `k = 0`
  to match `criticalSetSizeSpectrum Θ L` unconditionally.
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### Section 1 bridges: trivial-paratopism `lcsTheta`, `Table 1`, and Nelder links -/

@[simp]
theorem lcsTheta_one_eq_lcs {α : Type*} [Fintype α] [DecidableEq α] (L : LatinSquare α) :
    lcsTheta 1 L = L.lcs := by
  rw [lcsTheta_def, LatinSquare.lcs_def]
  congr 1
  ext m
  simp only [Set.mem_image, mem_thetaCriticalSets_iff, isThetaCriticalSet_one_iff,
    Set.mem_ofPred_eq]

@[simp]
theorem lcsThetaOrder_one_eq_lcsOrder (n : ℕ) :
    lcsThetaOrder n 1 = LatinSquare.lcsOrder n := by
  rw [lcsThetaOrder_def, LatinSquare.lcsOrder_def]
  congr 1
  ext m
  simp

/-- Exact evaluation `scsThetaOrder n 1 = n ^ 2 / 4` for trivial paratopism `1` and `n ≤ 3`,
matching Nelder's formula. -/
theorem scsThetaOrder_one_le_three_eq {n : ℕ} (hn : n ≤ 3) :
    scsThetaOrder n 1 = n ^ 2 / 4 := by
  rw [scsThetaOrder_one_eq_scsOrder]
  exact LatinSquare.scsOrder_eq_sq_div_four_of_le_three hn

/-- Exact `lcsThetaOrder n 1` evaluation for trivial paratopism `1` and `n ≤ 2`. -/
theorem lcsThetaOrder_one_le_two_eq {n : ℕ} (hn : n ≤ 2) :
    lcsThetaOrder n 1 = if n ≤ 1 then 0 else 1 := by
  rw [lcsThetaOrder_one_eq_lcsOrder]
  match n with
  | 0 => simp [LatinSquare.lcsOrder_zero]
  | 1 => simp [LatinSquare.lcsOrder_one]
  | 2 => simp [LatinSquare.lcsOrder_two]
  | _ + 3 => omega

/-- Curran--van Rees even-order bound restated in terms of `scsThetaOrder (2 * m) 1`. -/
theorem scsThetaOrder_one_two_mul_le (m : ℕ) : scsThetaOrder (2 * m) 1 ≤ m ^ 2 := by
  rw [scsThetaOrder_one_eq_scsOrder]
  exact LatinSquare.scsOrder_two_mul_le m

/-- Nelder's Critical Set Conjecture expressed via `scsThetaOrder n 1`. -/
theorem nelderCriticalSetConjecture_iff_scsThetaOrder :
    LatinSquare.NelderCriticalSetConjecture ↔ ∀ n : ℕ, scsThetaOrder n 1 = n ^ 2 / 4 := by
  simp [LatinSquare.nelderCriticalSetConjecture_iff]

/-! ### Power invariance of completability and $\Theta$-critical sets (Lemma 2.2 & Prop 2.3) -/

private lemma isPartialLatinSquare_of_isThetaCompletableTo {α : Type*} {Θ : Paratopism α}
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsThetaCompletableTo Θ P L) :
    IsPartialLatinSquare P :=
  (isThetaCompletableTo_iff.mp hP).1

private lemma isPartialLatinSquare_of_isThetaCriticalSet {α : Type*} {Θ : Paratopism α}
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsThetaCriticalSet Θ P L) :
    IsPartialLatinSquare P :=
  isPartialLatinSquare_of_isThetaCompletableTo
    (isUniquelyThetaCompletableTo_iff.mp (isThetaCriticalSet_iff.mp hP).1).1

private lemma partialExtends_of_isThetaCriticalSet {α : Type*} {Θ : Paratopism α}
    {P : α → α → Option α} {L : LatinSquare α} (hP : IsThetaCriticalSet Θ P L) :
    PartialExtends P L :=
  (isThetaCompletableTo_iff.mp
    (isUniquelyThetaCompletableTo_iff.mp (isThetaCriticalSet_iff.mp hP).1).1).2.2

private lemma filledCellCount_mono_of_partialRefines {α : Type*} [Fintype α]
    {P₁ P₂ : α → α → Option α} (h : PartialRefines P₁ P₂) :
    LatinSquare.filledCellCount P₁ ≤ LatinSquare.filledCellCount P₂ := by
  rw [filledCellCount_eq_ncard_partialTripleSet, filledCellCount_eq_ncard_partialTripleSet]
  exact Set.ncard_le_ncard (partialRefines_iff_partialTripleSet_subset.mp h) (Set.toFinite _)

/-- For $L \in \mathcal{L}(\Theta)$ and a partial Latin square `P`, `actPartial Θ P` is
$\Theta$-completable to `L` iff `P` is. -/
theorem isThetaCompletableTo_actPartial_iff {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) :
    IsThetaCompletableTo Θ (actPartial Θ P) L ↔ IsThetaCompletableTo Θ P L := by
  have hactL : actLatinSquare Θ L = L :=
    mem_autoparatopismGroup_iff.mp (mem_fixedLatinSquares_iff.mp hL)
  have hconj : Θ * Θ * Θ⁻¹ = Θ := mul_inv_cancel_right Θ Θ
  simpa [hactL, hconj] using isThetaCompletableTo_actPartial_conj_iff hP Θ Θ L

/-- If `P` is $\Theta$-completable to $L \in \mathcal{L}(\Theta)$, then so is
`actPartial Θ P`. -/
theorem isThetaCompletableTo_actPartial {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α}
    (hP : IsThetaCompletableTo Θ P L) :
    IsThetaCompletableTo Θ (actPartial Θ P) L :=
  (isThetaCompletableTo_actPartial_iff hL (isPartialLatinSquare_of_isThetaCompletableTo hP)).mpr hP

/-- For $L \in \mathcal{L}(\Theta)$ and a partial Latin square `P`, `actPartial Θ P` is uniquely
$\Theta$-completable to `L` iff `P` is. -/
theorem isUniquelyThetaCompletableTo_actPartial_iff {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) :
    IsUniquelyThetaCompletableTo Θ (actPartial Θ P) L ↔
      IsUniquelyThetaCompletableTo Θ P L := by
  have hactL : actLatinSquare Θ L = L :=
    mem_autoparatopismGroup_iff.mp (mem_fixedLatinSquares_iff.mp hL)
  have hconj : Θ * Θ * Θ⁻¹ = Θ := mul_inv_cancel_right Θ Θ
  simpa [hactL, hconj] using isUniquelyThetaCompletableTo_actPartial_conj_iff hP Θ Θ L

/-- If `P` is uniquely $\Theta$-completable to $L \in \mathcal{L}(\Theta)$, then so is
`actPartial Θ P`. -/
theorem isUniquelyThetaCompletableTo_actPartial {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α}
    (hP : IsUniquelyThetaCompletableTo Θ P L) :
    IsUniquelyThetaCompletableTo Θ (actPartial Θ P) L :=
  (isUniquelyThetaCompletableTo_actPartial_iff hL
    (isPartialLatinSquare_of_isThetaCompletableTo
      (isUniquelyThetaCompletableTo_iff.mp hP).1)).mpr hP

/-- Unbundled `IsThetaCompletable` invariance under `actPartial Θ`. -/
theorem isThetaCompletable_actPartial_iff {α : Type*} (Θ : Paratopism α)
    {P : α → α → Option α} (hP : IsPartialLatinSquare P) :
    IsThetaCompletable Θ (actPartial Θ P) ↔ IsThetaCompletable Θ P := by
  have hconj : Θ * Θ * Θ⁻¹ = Θ := mul_inv_cancel_right Θ Θ
  simpa [hconj] using isThetaCompletable_actPartial_conj_iff hP Θ Θ

/-- Unbundled `IsUniquelyThetaCompletable` invariance under `actPartial Θ`. -/
theorem isUniquelyThetaCompletable_actPartial_iff {α : Type*} (Θ : Paratopism α)
    {P : α → α → Option α} (hP : IsPartialLatinSquare P) :
    IsUniquelyThetaCompletable Θ (actPartial Θ P) ↔ IsUniquelyThetaCompletable Θ P := by
  have hconj : Θ * Θ * Θ⁻¹ = Θ := mul_inv_cancel_right Θ Θ
  simpa [hconj] using isUniquelyThetaCompletable_actPartial_conj_iff hP Θ Θ

/-- For $L \in \mathcal{L}(\Theta)$ and a partial Latin square `P`, `actPartial Θ P` is a
$\Theta$-critical set of `L` iff `P` is. -/
theorem isThetaCriticalSet_actPartial_iff {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) :
    IsThetaCriticalSet Θ (actPartial Θ P) L ↔ IsThetaCriticalSet Θ P L := by
  have hactL : actLatinSquare Θ L = L :=
    mem_autoparatopismGroup_iff.mp (mem_fixedLatinSquares_iff.mp hL)
  have hconj : Θ * Θ * Θ⁻¹ = Θ := mul_inv_cancel_right Θ Θ
  simpa [hactL, hconj] using isThetaCriticalSet_actPartial_conj_iff hP Θ Θ L

/-- Membership equivalence on `thetaCriticalSets` for `actPartial Θ P`. -/
theorem mem_thetaCriticalSets_actPartial_iff {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α}
    (hP : IsPartialLatinSquare P) :
    actPartial Θ P ∈ thetaCriticalSets Θ L ↔ P ∈ thetaCriticalSets Θ L := by
  rw [mem_thetaCriticalSets_iff, mem_thetaCriticalSets_iff]
  exact isThetaCriticalSet_actPartial_iff hL hP

/-- If $L \in \mathcal{L}(\Theta)$ and $P \in \mathrm{CS}_\Theta(L)$, then
$P^\Theta \in \mathrm{CS}_\Theta(L)$. -/
theorem actPartial_mem_thetaCriticalSets {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α}
    (hP : P ∈ thetaCriticalSets Θ L) :
    actPartial Θ P ∈ thetaCriticalSets Θ L :=
  (mem_thetaCriticalSets_actPartial_iff hL
    (isPartialLatinSquare_of_isThetaCriticalSet (mem_thetaCriticalSets_iff.mp hP))).mpr hP

/-- For every `k : ℕ`, if $L \in \mathcal{L}(\Theta)$ and $P \in \mathrm{CS}_\Theta(L)$, then
$P^{\Theta^k} \in \mathrm{CS}_\Theta(L)$. -/
theorem actPartial_pow_mem_thetaCriticalSets {α : Type*} {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α}
    (hP : P ∈ thetaCriticalSets Θ L) (k : ℕ) :
    actPartial (Θ ^ k) P ∈ thetaCriticalSets Θ L := by
  have hPLS : IsPartialLatinSquare P :=
    isPartialLatinSquare_of_isThetaCriticalSet (mem_thetaCriticalSets_iff.mp hP)
  induction k with
  | zero => simpa using hP
  | succ m ih =>
    rw [pow_succ', ← actPartial_mul hPLS]
    exact actPartial_mem_thetaCriticalSets hL ih

/-! ### Power inclusion, Lemma 2.4, Proposition 2.5, and orders $n = 1, 2$ -/

/-- Every Latin square fixed by `Θ` is fixed by every natural power `Θ ^ k`:
$\mathcal{L}(\Theta) \subseteq \mathcal{L}(\Theta^k)$. -/
theorem fixedLatinSquares_subset_pow {α : Type*} (Θ : Paratopism α) (k : ℕ) :
    fixedLatinSquares Θ ⊆ fixedLatinSquares (Θ ^ k) := fun L hL ↦
  mem_fixedLatinSquares_iff.mpr
    ((autoparatopismGroup L).pow_mem (mem_fixedLatinSquares_iff.mp hL) k)

/-- If $L \in \mathcal{L}(\Theta)$ and `P` is uniquely $\Theta^k$-completable to `L`, then `P` is
also uniquely $\Theta$-completable to `L`. -/
theorem isUniquelyThetaCompletableTo_of_pow {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    (hL : L ∈ fixedLatinSquares Θ) {P : α → α → Option α} {k : ℕ}
    (hP : IsUniquelyThetaCompletableTo (Θ ^ k) P L) :
    IsUniquelyThetaCompletableTo Θ P L := by
  rw [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff] at hP ⊢
  exact ⟨⟨hP.1.1, hL, hP.1.2.2⟩,
    fun L' hL' hExt ↦ hP.2 L' (fixedLatinSquares_subset_pow Θ k hL') hExt⟩

/-- Every $\Theta^k$-critical set of $L \in \mathcal{L}(\Theta)$ contains a $\Theta$-critical set
of `L`. -/
theorem exists_subset_thetaCriticalSets_of_pow {α : Type*} [Finite α]
    {Θ : Paratopism α} {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) (k : ℕ)
    {P : α → α → Option α} (hP : P ∈ thetaCriticalSets (Θ ^ k) L) :
    ∃ Q, PartialRefines Q P ∧ Q ∈ thetaCriticalSets Θ L := by
  cases nonempty_fintype α
  have hU : IsUniquelyThetaCompletableTo (Θ ^ k) P L :=
    (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  obtain ⟨Q, hQP, hQcrit, _⟩ :=
    exists_partialRefines_isThetaCriticalSet (isUniquelyThetaCompletableTo_of_pow hL hU)
  exact ⟨Q, hQP, mem_thetaCriticalSets_iff.mpr hQcrit⟩

/-- For every $L \in \mathcal{L}(\Theta)$, $\mathrm{scs}_\Theta(L) \le \mathrm{scs}(L)$. -/
theorem scsTheta_le_scs {α : Type*} [Fintype α] [DecidableEq α] {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) :
    scsTheta Θ L ≤ L.scs := by
  rw [← scsTheta_one_eq_scs L, ← pow_zero Θ]
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta (fixedLatinSquares_subset_pow Θ 0 hL)
  obtain ⟨Q, hQP, hQ⟩ := exists_subset_thetaCriticalSets_of_pow hL 0 hP
  exact (scsTheta_le_filledCellCount hQ).trans
    ((filledCellCount_mono_of_partialRefines hQP).trans_eq hcnt)

/-- Every `Θ : Paratopism (Fin 0)` and `L : LatinSquare (Fin 0)` satisfy `scsTheta Θ L = 0`. -/
theorem scsTheta_fin_zero (Θ : Paratopism (Fin 0)) (L : LatinSquare (Fin 0)) :
    scsTheta Θ L = 0 := by
  obtain ⟨P, -, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta
    (show L ∈ fixedLatinSquares Θ by
      rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
      exact LatinSquare.ext fun i ↦ i.elim0)
  rw [← hcnt]
  exact Nat.eq_zero_of_le_zero (by simpa using LatinSquare.filledCellCount_le_card_mul P)

/-- Every `Θ : Paratopism (Fin 0)` and `L : LatinSquare (Fin 0)` satisfy `lcsTheta Θ L = 0`. -/
theorem lcsTheta_fin_zero (Θ : Paratopism (Fin 0)) (L : LatinSquare (Fin 0)) :
    lcsTheta Θ L = 0 := by
  obtain ⟨P, -, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta
    (show L ∈ fixedLatinSquares Θ by
      rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
      exact LatinSquare.ext fun i ↦ i.elim0)
  rw [← hcnt]
  exact Nat.eq_zero_of_le_zero (by simpa using LatinSquare.filledCellCount_le_card_mul P)

/-- For order `n = 0`, every paratopism `Θ : Paratopism (Fin 0)` satisfies
`scsThetaOrder 0 Θ = 0`. -/
theorem scsThetaOrder_fin_zero (Θ : Paratopism (Fin 0)) : scsThetaOrder 0 Θ = 0 := by
  rw [scsThetaOrder_def]
  let L₀ : LatinSquare (Fin 0) :=
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  have heq : (scsTheta Θ) '' fixedLatinSquares Θ = {0} := by
    ext m
    simp only [Set.mem_image, Set.mem_singleton_iff, scsTheta_fin_zero]
    exact ⟨fun ⟨_, _, hm⟩ ↦ hm.symm, fun hm ↦
      ⟨L₀, by
        rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
        exact LatinSquare.ext fun i ↦ i.elim0, hm.symm⟩⟩
  rw [heq, csInf_singleton]

/-- For order `n = 0`, every paratopism `Θ : Paratopism (Fin 0)` satisfies
`lcsThetaOrder 0 Θ = 0`. -/
theorem lcsThetaOrder_fin_zero (Θ : Paratopism (Fin 0)) : lcsThetaOrder 0 Θ = 0 := by
  rw [lcsThetaOrder_def]
  let L₀ : LatinSquare (Fin 0) :=
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  have heq : (lcsTheta Θ) '' fixedLatinSquares Θ = {0} := by
    ext m
    simp only [Set.mem_image, Set.mem_singleton_iff, lcsTheta_fin_zero]
    exact ⟨fun ⟨_, _, hm⟩ ↦ hm.symm, fun hm ↦
      ⟨L₀, by
        rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
        exact LatinSquare.ext fun i ↦ i.elim0, hm.symm⟩⟩
  rw [heq, csSup_singleton]

/-- Every `Θ : Paratopism (Fin 1)` and `L : LatinSquare (Fin 1)` satisfy `scsTheta Θ L = 0`. -/
theorem scsTheta_fin_one (Θ : Paratopism (Fin 1)) (L : LatinSquare (Fin 1)) :
    scsTheta Θ L = 0 := by
  obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta
    (show L ∈ fixedLatinSquares Θ by
      rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
      exact LatinSquare.ext fun _ _ ↦ Subsingleton.elim _ _)
  rw [← hcnt, LatinSquare.filledCellCount_def, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro ⟨r, c⟩ hmem
  rw [LatinSquare.mem_filledCells_iff] at hmem
  obtain ⟨L', _, hne, -⟩ := (isThetaCriticalSet_iff_eraseCell.mp
    (mem_thetaCriticalSets_iff.mp hP)).2 r c hmem
  exact hne (LatinSquare.ext fun _ _ ↦ Subsingleton.elim _ _)

/-- Every `Θ : Paratopism (Fin 1)` and `L : LatinSquare (Fin 1)` satisfy `lcsTheta Θ L = 0`. -/
theorem lcsTheta_fin_one (Θ : Paratopism (Fin 1)) (L : LatinSquare (Fin 1)) :
    lcsTheta Θ L = 0 := by
  obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta
    (show L ∈ fixedLatinSquares Θ by
      rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
      exact LatinSquare.ext fun _ _ ↦ Subsingleton.elim _ _)
  rw [← hcnt, LatinSquare.filledCellCount_def, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro ⟨r, c⟩ hmem
  rw [LatinSquare.mem_filledCells_iff] at hmem
  obtain ⟨L', _, hne, -⟩ := (isThetaCriticalSet_iff_eraseCell.mp
    (mem_thetaCriticalSets_iff.mp hP)).2 r c hmem
  exact hne (LatinSquare.ext fun _ _ ↦ Subsingleton.elim _ _)

/-- For order `n = 1`, every paratopism `Θ : Paratopism (Fin 1)` satisfies
`scsThetaOrder 1 Θ = 0`. -/
theorem scsThetaOrder_fin_one (Θ : Paratopism (Fin 1)) : scsThetaOrder 1 Θ = 0 := by
  rw [scsThetaOrder_def]
  have heq : (scsTheta Θ) '' fixedLatinSquares Θ = {0} := by
    ext m
    simp only [Set.mem_image, Set.mem_singleton_iff, scsTheta_fin_one]
    exact ⟨fun ⟨_, _, hm⟩ ↦ hm.symm, fun hm ↦
      ⟨LatinSquare.add (Fin 1), by
        rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
        exact LatinSquare.ext fun _ _ ↦ Subsingleton.elim _ _, hm.symm⟩⟩
  rw [heq, csInf_singleton]

/-- For order `n = 1`, every paratopism `Θ : Paratopism (Fin 1)` satisfies
`lcsThetaOrder 1 Θ = 0`. -/
theorem lcsThetaOrder_fin_one (Θ : Paratopism (Fin 1)) : lcsThetaOrder 1 Θ = 0 := by
  rw [lcsThetaOrder_def]
  have heq : (lcsTheta Θ) '' fixedLatinSquares Θ = {0} := by
    ext m
    simp only [Set.mem_image, Set.mem_singleton_iff, lcsTheta_fin_one]
    exact ⟨fun ⟨_, _, hm⟩ ↦ hm.symm, fun hm ↦
      ⟨LatinSquare.add (Fin 1), by
        rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
        exact LatinSquare.ext fun _ _ ↦ Subsingleton.elim _ _, hm.symm⟩⟩
  rw [heq, csSup_singleton]

private lemma latinSquare_fin_two_eq_or_eq (L₁ L₂ M : LatinSquare (Fin 2)) (hne : L₁ ≠ L₂) :
    M = L₁ ∨ M = L₂ := by
  have hfin2 : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide
  have hval : ∀ (A B : LatinSquare (Fin 2)), A 0 0 = B 0 0 → A = B := fun A B h00 ↦ by
    have h01 : A 0 1 = B 0 1 := hfin2 (A 0 0) (A 0 1) (B 0 1)
      (fun h ↦ absurd (A.row_injective 0 h.symm) (by decide))
      (h00 ▸ fun h ↦ absurd (B.row_injective 0 h.symm) (by decide))
    have h10 : A 1 0 = B 1 0 := hfin2 (A 0 0) (A 1 0) (B 1 0)
      (fun h ↦ absurd (A.col_injective 0 h.symm) (by decide))
      (h00 ▸ fun h ↦ absurd (B.col_injective 0 h.symm) (by decide))
    have h11 : A 1 1 = B 1 1 := hfin2 (A 1 0) (A 1 1) (B 1 1)
      (fun h ↦ absurd (A.row_injective 1 h.symm) (by decide))
      (h10 ▸ fun h ↦ absurd (B.row_injective 1 h.symm) (by decide))
    refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
    match r, c with
    | 0, 0 => exact h00 | 0, 1 => exact h01
    | 1, 0 => exact h10 | 1, 1 => exact h11
    | _ + 2, _ | _, _ + 2 => omega
  by_cases hM1 : M 0 0 = L₁ 0 0
  · exact Or.inl (hval M L₁ hM1)
  · exact Or.inr (hval M L₂ (hfin2 (L₁ 0 0) (M 0 0) (L₂ 0 0)
      (Ne.symm hM1) fun h ↦ hne (hval L₁ L₂ h)))

/-- For order `n = 2`, there are only two Latin squares, so any paratopism fixing at least one
`L : LatinSquare (Fin 2)` fixes every `LatinSquare (Fin 2)`. -/
theorem fixedLatinSquares_eq_univ_of_fin_two {Θ : Paratopism (Fin 2)} {L : LatinSquare (Fin 2)}
    (hL : L ∈ fixedLatinSquares Θ) :
    fixedLatinSquares Θ = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro M
  by_cases hML : M = L
  · exact hML ▸ hL
  · have hact_ne : actLatinSquare Θ M ≠ L := fun hEq ↦ by
      have hM : M = actLatinSquare Θ⁻¹ L := by
        rw [← hEq, actLatinSquare_inv_self]
      have hLinv : actLatinSquare Θ⁻¹ L = L := by
        calc
          actLatinSquare Θ⁻¹ L = actLatinSquare Θ⁻¹ (actLatinSquare Θ L) := by
            rw [mem_autoparatopismGroup_iff.mp (mem_fixedLatinSquares_iff.mp hL)]
          _ = L := actLatinSquare_inv_self Θ L
      exact hML (hM.trans hLinv)
    rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff]
    rcases latinSquare_fin_two_eq_or_eq L M (actLatinSquare Θ M) (Ne.symm hML) with h1 | h2
    · exact (hact_ne h1).elim
    · exact h2

theorem thetaCriticalSets_eq_critical_of_fin_two {Θ : Paratopism (Fin 2)}
    {L : LatinSquare (Fin 2)} (hL : L ∈ fixedLatinSquares Θ) :
    thetaCriticalSets Θ L = {P | LatinSquare.IsCriticalSet P L} := by
  have huniv : fixedLatinSquares Θ = Set.univ := fixedLatinSquares_eq_univ_of_fin_two hL
  have hU_eq : ∀ (Q : Fin 2 → Fin 2 → Option (Fin 2)) (M : LatinSquare (Fin 2)),
      IsUniquelyThetaCompletableTo Θ Q M ↔ IsUniquelyThetaCompletableTo 1 Q M := fun Q M ↦ by
    simp only [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff, huniv,
      fixedLatinSquares_one, Set.mem_univ]
  ext P
  rw [mem_thetaCriticalSets_iff, Set.mem_ofPred_eq, ← isThetaCriticalSet_one_iff,
    isThetaCriticalSet_iff, isThetaCriticalSet_iff]
  simp only [isUniquelyThetaCompletable_iff, hU_eq]

/-- Every `L ∈ fixedLatinSquares Θ` of order `2` satisfies `scsTheta Θ L = 1`. -/
theorem scsTheta_fin_two {Θ : Paratopism (Fin 2)} {L : LatinSquare (Fin 2)}
    (hL : L ∈ fixedLatinSquares Θ) : scsTheta Θ L = 1 := by
  have h1 : thetaCriticalSets (1 : Paratopism (Fin 2)) L = {P | LatinSquare.IsCriticalSet P L} :=
    thetaCriticalSets_eq_critical_of_fin_two (by simp)
  rw [scsTheta_def, thetaCriticalSets_eq_critical_of_fin_two hL, ← h1, ← scsTheta_def,
    scsTheta_one_eq_scs]
  obtain ⟨P, hP, hcnt⟩ := LatinSquare.exists_isCriticalSet_filledCellCount_eq_scs L
  rw [← hcnt, LatinSquare.filledCellCount_eq_one_of_isCriticalSet_fin_two hP]

/-- Every `L ∈ fixedLatinSquares Θ` of order `2` satisfies `lcsTheta Θ L = 1`. -/
theorem lcsTheta_fin_two {Θ : Paratopism (Fin 2)} {L : LatinSquare (Fin 2)}
    (hL : L ∈ fixedLatinSquares Θ) : lcsTheta Θ L = 1 := by
  have h1 : thetaCriticalSets (1 : Paratopism (Fin 2)) L = {P | LatinSquare.IsCriticalSet P L} :=
    thetaCriticalSets_eq_critical_of_fin_two (by simp)
  rw [lcsTheta_def, thetaCriticalSets_eq_critical_of_fin_two hL, ← h1, ← lcsTheta_def,
    lcsTheta_one_eq_lcs, LatinSquare.lcs_fin_two L]

/-- For order `n = 2`, every paratopism `Θ : Paratopism (Fin 2)` with nonempty fixed locus
satisfies `scsThetaOrder 2 Θ = 1`. -/
theorem scsThetaOrder_fin_two {Θ : Paratopism (Fin 2)}
    (hne : (fixedLatinSquares Θ).Nonempty) : scsThetaOrder 2 Θ = 1 := by
  obtain ⟨L, hL⟩ := hne
  rw [scsThetaOrder_def]
  have heq : (scsTheta Θ) '' fixedLatinSquares Θ = {1} := by
    ext m
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨L', hL', hm⟩ ↦ hm ▸ scsTheta_fin_two hL',
      fun hm ↦ ⟨L, hL, hm ▸ scsTheta_fin_two hL⟩⟩
  rw [heq, csInf_singleton]

/-- For order `n = 2`, every paratopism `Θ : Paratopism (Fin 2)` with nonempty fixed locus
satisfies `lcsThetaOrder 2 Θ = 1`. -/
theorem lcsThetaOrder_fin_two {Θ : Paratopism (Fin 2)}
    (hne : (fixedLatinSquares Θ).Nonempty) : lcsThetaOrder 2 Θ = 1 := by
  obtain ⟨L, hL⟩ := hne
  rw [lcsThetaOrder_def]
  have heq : (lcsTheta Θ) '' fixedLatinSquares Θ = {1} := by
    ext m
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨L', hL', hm⟩ ↦ hm ▸ lcsTheta_fin_two hL',
      fun hm ↦ ⟨L, hL, hm ▸ lcsTheta_fin_two hL⟩⟩
  rw [heq, csSup_singleton]

/-- For $L \in \mathcal{L}(\Theta)$ and every `k : ℕ`,
$\mathrm{scs}_\Theta(L) \le \mathrm{scs}_{\Theta^k}(L)$. -/
theorem scsTheta_le_scsTheta_pow {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) (k : ℕ) :
    scsTheta Θ L ≤ scsTheta (Θ ^ k) L := by
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta (fixedLatinSquares_subset_pow Θ k hL)
  obtain ⟨Q, hQP, hQ⟩ := exists_subset_thetaCriticalSets_of_pow hL k hP
  exact (scsTheta_le_filledCellCount hQ).trans
    ((filledCellCount_mono_of_partialRefines hQP).trans_eq hcnt)

/-- Per-square minimum bound
$\mathrm{scs}_\Theta(L) \le \min_{0 \le k < o(\Theta)} \mathrm{scs}_{\Theta^k}(L)$ via
`Finset.inf'`. -/
theorem scsTheta_le_inf'_pow {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) :
    scsTheta Θ L ≤
      (Finset.range (orderOf Θ)).inf'
        (Finset.nonempty_range_iff.mpr (orderOf_pos Θ).ne')
        fun k ↦ scsTheta (Θ ^ k) L :=
  Finset.le_inf' _ _ fun k _ ↦ scsTheta_le_scsTheta_pow hL k

/-- Per-square `sInf` bound
$\mathrm{scs}_\Theta(L) \le \inf \{ \mathrm{scs}_{\Theta^k}(L) \mid k < o(\Theta) \}$. -/
theorem scsTheta_le_sInf_pow {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) :
    scsTheta Θ L ≤ sInf {m : ℕ | ∃ k < orderOf Θ, scsTheta (Θ ^ k) L = m} := by
  have hne : {m : ℕ | ∃ k < orderOf Θ, scsTheta (Θ ^ k) L = m}.Nonempty :=
    ⟨scsTheta (Θ ^ 0) L, 0, orderOf_pos Θ, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨k, _, rfl⟩
  exact scsTheta_le_scsTheta_pow hL k

/-- Restricted `sInf` bound for `scsThetaOrder`: $\mathrm{scs}_\Theta(n)$ is at most the infimum
of $\mathrm{scs}_{\Theta^k}(L)$ over $L \in \mathcal{L}(\Theta)$. -/
theorem scsThetaOrder_le_sInf_pow_image {n : ℕ} {Θ : Paratopism (Fin n)}
    (hne : (fixedLatinSquares Θ).Nonempty) (k : ℕ) :
    scsThetaOrder n Θ ≤ sInf ((scsTheta (Θ ^ k)) '' fixedLatinSquares Θ) := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨L, hL, rfl⟩
  rw [scsThetaOrder_def]
  have hmem : scsTheta Θ L ∈ (scsTheta Θ) '' fixedLatinSquares Θ := ⟨L, hL, rfl⟩
  exact (Nat.sInf_le hmem).trans (scsTheta_le_scsTheta_pow hL k)

/-- Restricted minimum bound for `scsThetaOrder`: $\mathrm{scs}_\Theta(n)$ is at most
$\min_{0 \le k < o(\Theta)} \inf_{L \in \mathcal{L}(\Theta)} \mathrm{scs}_{\Theta^k}(L)$ via
`Finset.inf'`. -/
theorem scsThetaOrder_le_inf'_pow_image {n : ℕ} {Θ : Paratopism (Fin n)}
    (hne : (fixedLatinSquares Θ).Nonempty) :
    scsThetaOrder n Θ ≤
      (Finset.range (orderOf Θ)).inf'
        (Finset.nonempty_range_iff.mpr (orderOf_pos Θ).ne')
        fun k ↦ sInf ((scsTheta (Θ ^ k)) '' fixedLatinSquares Θ) :=
  Finset.le_inf' _ _ fun k _ ↦ scsThetaOrder_le_sInf_pow_image hne k

/-- Order-level power comparison `scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)` when
`fixedLatinSquares (Θ ^ k) = fixedLatinSquares Θ`. -/
theorem scsThetaOrder_le_scsThetaOrder_pow_of_fixed_eq {n : ℕ} {Θ : Paratopism (Fin n)}
    (hne : (fixedLatinSquares Θ).Nonempty) {k : ℕ}
    (hfix : fixedLatinSquares (Θ ^ k) = fixedLatinSquares Θ) :
    scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k) := by
  rw [scsThetaOrder_def (Θ := Θ ^ k), hfix]
  exact scsThetaOrder_le_sInf_pow_image hne k

/-- Order-level power comparison `scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)` whenever
`Nat.Coprime k (orderOf Θ)`. -/
theorem scsThetaOrder_le_scsThetaOrder_pow_of_coprime {n : ℕ} {Θ : Paratopism (Fin n)}
    (hne : (fixedLatinSquares Θ).Nonempty) {k : ℕ} (hcop : Nat.Coprime k (orderOf Θ)) :
    scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k) := by
  refine scsThetaOrder_le_scsThetaOrder_pow_of_fixed_eq hne ?_
  refine Set.Subset.antisymm (fun L hLk ↦ ?_) (fixedLatinSquares_subset_pow Θ k)
  have hpos : 0 < orderOf Θ := orderOf_pos Θ
  by_cases h1 : orderOf Θ = 1
  · have hΘ1 : Θ = 1 := orderOf_eq_one_iff.mp h1
    simp [hΘ1]
  · have hgt : 1 < orderOf Θ := by omega
    let f : Fin (orderOf Θ) → Fin (orderOf Θ) :=
      fun x ↦ ⟨(k * x.val) % orderOf Θ, Nat.mod_lt _ hpos⟩
    have hinj : Function.Injective f := fun x y hxy ↦ by
      have hmod : (k * x.val) % orderOf Θ = (k * y.val) % orderOf Θ := congrArg Fin.val hxy
      suffices hle : ∀ a b : Fin (orderOf Θ), a.val ≤ b.val →
          (k * a.val) % orderOf Θ = (k * b.val) % orderOf Θ → a = b by
        rcases le_total x.val y.val with h | h
        · exact hle x y h hmod
        · exact (hle y x h hmod.symm).symm
      intro a b hab hm
      have hdvd : orderOf Θ ∣ k * (b.val - a.val) := by
        rw [Nat.mul_sub]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left k hab)).mp hm
      have hdvd' : orderOf Θ ∣ b.val - a.val := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hzero : b.val - a.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      exact Fin.ext (by omega)
    obtain ⟨m, hm⟩ := (Finite.surjective_of_injective hinj) ⟨1, hgt⟩
    have hm1 : (k * m.val) % orderOf Θ = 1 := congrArg Fin.val hm
    have hpow : (Θ ^ k) ^ m.val = Θ := by
      rw [← pow_mul, ← pow_mod_orderOf Θ (k * m.val), hm1, pow_one]
    exact hpow ▸ fixedLatinSquares_subset_pow (Θ ^ k) m.val hLk

/-- Order-level power comparison `scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)` whenever a
minimizer `L` of `scsTheta (Θ ^ k)` belongs to `fixedLatinSquares Θ`. -/
theorem scsThetaOrder_le_scsThetaOrder_pow_of_minimizer {n : ℕ} {Θ : Paratopism (Fin n)} {k : ℕ}
    {L : LatinSquare (Fin n)} (hL : L ∈ fixedLatinSquares Θ)
    (hmin : scsTheta (Θ ^ k) L = scsThetaOrder n (Θ ^ k)) :
    scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k) := by
  calc
    scsThetaOrder n Θ ≤ scsTheta Θ L := by
      rw [scsThetaOrder_def]
      exact Nat.sInf_le ⟨L, hL, rfl⟩
    _ ≤ scsTheta (Θ ^ k) L := scsTheta_le_scsTheta_pow hL k
    _ = scsThetaOrder n (Θ ^ k) := hmin

/-- For order `n ≤ 2` and any paratopism `Θ` with nonempty fixed locus,
`scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)`. -/
theorem scsThetaOrder_le_scsThetaOrder_pow_of_le_two {n : ℕ} (hn : n ≤ 2)
    {Θ : Paratopism (Fin n)} (hne : (fixedLatinSquares Θ).Nonempty) (k : ℕ) :
    scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k) := by
  match n with
  | 0 => simp [scsThetaOrder_fin_zero]
  | 1 => simp [scsThetaOrder_fin_one]
  | 2 =>
    rw [scsThetaOrder_fin_two hne,
      scsThetaOrder_fin_two (hne.mono (fixedLatinSquares_subset_pow Θ k))]
  | _ + 3 => omega

/-- If `fixedLatinSquares Θ` is nonempty and `scsThetaOrder n (Θ ^ k) = 0`, then
`scsThetaOrder n Θ = 0`. -/
theorem scsThetaOrder_eq_zero_of_pow {n : ℕ} {Θ : Paratopism (Fin n)}
    (hne : (fixedLatinSquares Θ).Nonempty) {k : ℕ}
    (h0 : scsThetaOrder n (Θ ^ k) = 0) : scsThetaOrder n Θ = 0 := by
  obtain ⟨L, hLk, hscs⟩ :=
    Nat.sInf_mem ((hne.mono (fixedLatinSquares_subset_pow Θ k)).image (scsTheta (Θ ^ k)))
  have hscs0 : scsTheta (Θ ^ k) L = 0 := hscs.trans (scsThetaOrder_def n (Θ ^ k) ▸ h0)
  obtain ⟨P, hP, hcnt⟩ :=
    exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta hLk
  have hP0 : LatinSquare.filledCellCount P = 0 := hcnt.trans hscs0
  have hPnone : P = fun _ _ ↦ none := by
    funext r c
    by_contra hne'
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne'
    have hmem : (r, c) ∈ LatinSquare.filledCells P :=
      LatinSquare.mem_filledCells_iff.mpr (by simp [hs])
    have hpos : 0 < LatinSquare.filledCellCount P := by
      rw [LatinSquare.filledCellCount_def]
      exact Finset.card_pos.mpr ⟨(r, c), hmem⟩
    omega
  have hU := (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  have hfix_sub : fixedLatinSquares (Θ ^ k) ⊆ {L} := fun M hM ↦
    Set.mem_singleton_iff.mpr
      ((isUniquelyThetaCompletableTo_iff.mp hU).2 M hM fun _ _ _ hs ↦ by simp [hPnone] at hs)
  rcases hne with ⟨L₀, hL₀⟩
  have hL₀_eq : L₀ = L :=
    Set.mem_singleton_iff.mp (hfix_sub (fixedLatinSquares_subset_pow Θ k hL₀))
  have hfix_eq : fixedLatinSquares (Θ ^ k) = fixedLatinSquares Θ :=
    Set.Subset.antisymm (fun M hM ↦ by
      have : M = L := Set.mem_singleton_iff.mp (hfix_sub hM)
      exact this ▸ hL₀_eq ▸ hL₀) (fixedLatinSquares_subset_pow Θ k)
  exact Nat.le_zero.mp
    ((scsThetaOrder_le_scsThetaOrder_pow_of_fixed_eq ⟨L₀, hL₀⟩ hfix_eq).trans_eq h0)

/-- Order-level power comparison `scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)` whenever
`scsThetaOrder n Θ ≤ 1`. -/
theorem scsThetaOrder_le_scsThetaOrder_pow_of_le_one {n : ℕ} {Θ : Paratopism (Fin n)}
    (hne : (fixedLatinSquares Θ).Nonempty) (hle : scsThetaOrder n Θ ≤ 1) (k : ℕ) :
    scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0]; exact Nat.zero_le _
  · rw [h1]
    by_contra hlt
    have hpow0 : scsThetaOrder n (Θ ^ k) = 0 := by omega
    have hΘ0 : scsThetaOrder n Θ = 0 := scsThetaOrder_eq_zero_of_pow hne hpow0
    omega

/-- Order-level power comparison `scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)` whenever
`orderOf Θ` is prime and `scsThetaOrder n Θ ≤ scsThetaOrder n 1`. -/
theorem scsThetaOrder_le_scsThetaOrder_pow_of_prime_order {n : ℕ} {Θ : Paratopism (Fin n)}
    (hne : (fixedLatinSquares Θ).Nonempty) (hp : (orderOf Θ).Prime)
    (hle1 : scsThetaOrder n Θ ≤ scsThetaOrder n 1) (k : ℕ) :
    scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k) := by
  by_cases hd : orderOf Θ ∣ k
  · rcases hd with ⟨m, rfl⟩
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
    exact hle1
  · exact scsThetaOrder_le_scsThetaOrder_pow_of_coprime hne (hp.coprime_iff_not_dvd.mpr hd).symm

/-! ### Even-order involution `thetaHalf` and reduction to Nelder's Conjecture -/

/-- The fixed-point-free involution `x ↦ (x + m) mod (2 * m)` on `Fin (2 * m)` (and identity on
`Fin 0` when `m = 0`). -/
def halfShift (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun x := ⟨(x.val + m) % (2 * m), Nat.mod_lt _ x.pos⟩
  invFun x := ⟨(x.val + m) % (2 * m), Nat.mod_lt _ x.pos⟩
  left_inv x := by
    dsimp only; ext; simp only [Nat.mod_add_mod]
    rw [show x.val + m + m = x.val + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  right_inv x := by
    dsimp only; ext; simp only [Nat.mod_add_mod]
    rw [show x.val + m + m = x.val + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

@[simp]
lemma halfShift_apply (m : ℕ) (x : Fin (2 * m)) :
    (halfShift m x).val = (x.val + m) % (2 * m) := by rfl

@[simp]
lemma halfShift_halfShift (m : ℕ) (x : Fin (2 * m)) :
    halfShift m (halfShift m x) = x :=
  (halfShift m).left_inv x

@[simp]
lemma halfShift_symm (m : ℕ) : (halfShift m).symm = halfShift m := by rfl

lemma halfShift_ne_self {m : ℕ} (hm : 0 < m) (x : Fin (2 * m)) :
    halfShift m x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [halfShift_apply] at hv
  have hx := x.isLt
  by_cases hlt : x.val + m < 2 * m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- The involution autotopism `(1; (1, halfShift m, halfShift m))` on `Fin (2 * m)`. -/
def thetaHalf (m : ℕ) : Paratopism (Fin (2 * m)) :=
  Paratopism.ofPair 1 ![1, halfShift m, halfShift m]

lemma thetaHalf_def (m : ℕ) :
    thetaHalf m = Paratopism.ofPair 1 ![1, halfShift m, halfShift m] := by rfl

@[simp]
lemma thetaHalf_sq (m : ℕ) : thetaHalf m ^ 2 = 1 := by
  rw [sq, thetaHalf_def, Paratopism.ofPair_mul]
  apply Paratopism.ext_pair
  · simp
  · rw [Paratopism.compPerm_ofPair, Paratopism.compPerm_one]
    ext i x
    fin_cases i <;> simp [Equiv.Perm.mul_apply]

@[simp]
lemma thetaHalf_inv (m : ℕ) : (thetaHalf m)⁻¹ = thetaHalf m :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using thetaHalf_sq m)

private lemma mem_fixedLatinSquares_thetaHalf_iff {m : ℕ} (L : LatinSquare (Fin (2 * m))) :
    L ∈ fixedLatinSquares (thetaHalf m) ↔
      ∀ r c : Fin (2 * m), L r (halfShift m c) = halfShift m (L r c) := by
  rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff_tripleSet]
  have hsmul : ∀ e : Fin 3 → Fin (2 * m),
      thetaHalf m • e = ![e 0, halfShift m (e 1), halfShift m (e 2)] := fun e ↦ by
    ext i; fin_cases i <;> simp [thetaHalf_def]
  constructor
  · intro h r c
    have hm : thetaHalf m • ![r, c, L r c] ∈ (thetaHalf m • ·) '' L.tripleSet :=
      ⟨![r, c, L r c], LatinSquare.mem_tripleSet_iff.mpr rfl, rfl⟩
    rw [h, hsmul, LatinSquare.mem_tripleSet_iff] at hm
    simpa using hm
  · intro h
    ext e
    rw [Set.mem_image]
    refine ⟨?_, fun he ↦ ⟨thetaHalf m • e, ?_, by rw [← mul_smul, ← sq, thetaHalf_sq, one_smul]⟩⟩
    · rintro ⟨e', he', rfl⟩
      rw [hsmul, LatinSquare.mem_tripleSet_iff]
      simpa [LatinSquare.mem_tripleSet_iff.mp he'] using h (e' 0) (e' 1)
    · rw [hsmul, LatinSquare.mem_tripleSet_iff]
      simpa [LatinSquare.mem_tripleSet_iff.mp he] using h (e 0) (e 1)

/-- The back-circulant Latin square `LatinSquare.backCirculant (2 * m)` belongs to
`fixedLatinSquares (thetaHalf m)`. -/
theorem backCirculant_mem_fixedLatinSquares_thetaHalf (m : ℕ) :
    LatinSquare.backCirculant (2 * m) ∈ fixedLatinSquares (thetaHalf m) := by
  rw [mem_fixedLatinSquares_thetaHalf_iff]
  intro r c; ext; simp [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma halfShift_eq_or_ne_lt {m : ℕ} (a b : Fin m) :
    (⟨a.val, by omega⟩ : Fin (2 * m)) ≠ halfShift m ⟨b.val, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [halfShift_apply] at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private noncomputable def thetaHalfRow {m : ℕ} (hm : 0 < m)
    (L : LatinSquare (Fin (2 * m))) (s b : Fin m) : Fin (2 * m) :=
  Classical.choose (L.col_surjective ⟨b.val, by omega⟩ ⟨s.val, by omega⟩)

private lemma thetaHalfRow_spec {m : ℕ} (hm : 0 < m)
    (L : LatinSquare (Fin (2 * m))) (s b : Fin m) :
    L (thetaHalfRow hm L s b) ⟨b.val, by omega⟩ = ⟨s.val, by omega⟩ :=
  Classical.choose_spec (L.col_surjective ⟨b.val, by omega⟩ ⟨s.val, by omega⟩)

private noncomputable def thetaHalfRowPartner {m : ℕ} (hm : 0 < m)
    (L : LatinSquare (Fin (2 * m))) (s b : Fin m) : Fin (2 * m) :=
  Classical.choose (L.col_surjective ⟨b.val, by omega⟩ (halfShift m ⟨s.val, by omega⟩))

private lemma thetaHalfRowPartner_spec {m : ℕ} (hm : 0 < m)
    (L : LatinSquare (Fin (2 * m))) (s b : Fin m) :
    L (thetaHalfRowPartner hm L s b) ⟨b.val, by omega⟩ = halfShift m ⟨s.val, by omega⟩ :=
  Classical.choose_spec (L.col_surjective ⟨b.val, by omega⟩ (halfShift m ⟨s.val, by omega⟩))

private noncomputable def thetaHalfSwitchTable {m : ℕ} (hm : 0 < m)
    (L : LatinSquare (Fin (2 * m))) (s b : Fin m) (r c : Fin (2 * m)) : Fin (2 * m) := by
  classical
  exact if (r = thetaHalfRow hm L s b ∨ r = thetaHalfRowPartner hm L s b) ∧
      (c = ⟨b.val, by omega⟩ ∨ c = halfShift m ⟨b.val, by omega⟩) then
    halfShift m (L r c)
  else L r c

private lemma thetaHalfSwitchTable_isLatinRectangle {m : ℕ} (hm : 0 < m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ fixedLatinSquares (thetaHalf m)) (s b : Fin m) :
    IsLatinRectangle (thetaHalfSwitchTable hm L s b) := by
  classical
  have hstep := (mem_fixedLatinSquares_thetaHalf_iff L).mp hL
  set i := thetaHalfRow hm L s b
  set i' := thetaHalfRowPartner hm L s b
  set j : Fin (2 * m) := ⟨b.val, by omega⟩
  set σ : Fin (2 * m) := ⟨s.val, by omega⟩
  have hij : L i j = σ := thetaHalfRow_spec hm L s b
  have hi'j : L i' j = halfShift m σ := thetaHalfRowPartner_spec hm L s b
  have hij' : L i (halfShift m j) = halfShift m σ := by rw [hstep, hij]
  have hi'j' : L i' (halfShift m j) = σ := by rw [hstep, hi'j, halfShift_halfShift]
  have hrow_swap : ∀ {r c₁ : Fin (2 * m)}, (r = i ∨ r = i') → (c₁ = j ∨ c₁ = halfShift m j) →
      ∃ c₀, (c₀ = j ∨ c₀ = halfShift m j) ∧ halfShift m (L r c₁) = L r c₀ := by
    rintro r c₁ (rfl | rfl) (rfl | rfl)
    · exact ⟨halfShift m j, Or.inr rfl, by rw [hij, hij']⟩
    · exact ⟨j, Or.inl rfl, by rw [hij', halfShift_halfShift, hij]⟩
    · exact ⟨halfShift m j, Or.inr rfl, by rw [hi'j, halfShift_halfShift, hi'j']⟩
    · exact ⟨j, Or.inl rfl, by rw [hi'j', hi'j]⟩
  have hcol_swap : ∀ {r₁ c : Fin (2 * m)}, (r₁ = i ∨ r₁ = i') → (c = j ∨ c = halfShift m j) →
      ∃ r₀, (r₀ = i ∨ r₀ = i') ∧ halfShift m (L r₁ c) = L r₀ c := by
    rintro r₁ c (rfl | rfl) (rfl | rfl)
    · exact ⟨i', Or.inr rfl, by rw [hij, hi'j]⟩
    · exact ⟨i', Or.inr rfl, by rw [hij', halfShift_halfShift, hi'j']⟩
    · exact ⟨i, Or.inl rfl, by rw [hi'j, halfShift_halfShift, hij]⟩
    · exact ⟨i, Or.inl rfl, by rw [hi'j', hij']⟩
  rw [isLatinRectangle_iff]
  refine ⟨fun r c₁ c₂ heq ↦ ?_, fun c r₁ r₂ heq ↦ ?_⟩
  · change (if (r = i ∨ r = i') ∧ (c₁ = j ∨ c₁ = halfShift m j) then
        halfShift m (L r c₁) else L r c₁) =
      (if (r = i ∨ r = i') ∧ (c₂ = j ∨ c₂ = halfShift m j) then
        halfShift m (L r c₂) else L r c₂) at heq
    by_cases h₁ : (r = i ∨ r = i') ∧ (c₁ = j ∨ c₁ = halfShift m j) <;>
      by_cases h₂ : (r = i ∨ r = i') ∧ (c₂ = j ∨ c₂ = halfShift m j)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁),
        ite_eq_left_of_eq_true _ _ (eq_true h₂)] at heq
      exact L.row_injective r ((halfShift m).injective heq)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁),
        ite_eq_right_of_eq_false _ _ (eq_false h₂)] at heq
      obtain ⟨c₀, hc₀, hval⟩ := hrow_swap h₁.1 h₁.2
      exact absurd (L.row_injective r (hval.symm.trans heq)) fun h ↦ h₂ ⟨h₁.1, h ▸ hc₀⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
        ite_eq_left_of_eq_true _ _ (eq_true h₂)] at heq
      obtain ⟨c₀, hc₀, hval⟩ := hrow_swap h₂.1 h₂.2
      exact absurd (L.row_injective r (heq.trans hval)) fun h ↦ h₁ ⟨h₂.1, h ▸ hc₀⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
        ite_eq_right_of_eq_false _ _ (eq_false h₂)] at heq
      exact L.row_injective r heq
  · change (if (r₁ = i ∨ r₁ = i') ∧ (c = j ∨ c = halfShift m j) then
        halfShift m (L r₁ c) else L r₁ c) =
      (if (r₂ = i ∨ r₂ = i') ∧ (c = j ∨ c = halfShift m j) then
        halfShift m (L r₂ c) else L r₂ c) at heq
    by_cases h₁ : (r₁ = i ∨ r₁ = i') ∧ (c = j ∨ c = halfShift m j) <;>
      by_cases h₂ : (r₂ = i ∨ r₂ = i') ∧ (c = j ∨ c = halfShift m j)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁),
        ite_eq_left_of_eq_true _ _ (eq_true h₂)] at heq
      exact L.col_injective c ((halfShift m).injective heq)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁),
        ite_eq_right_of_eq_false _ _ (eq_false h₂)] at heq
      obtain ⟨r₀, hr₀, hval⟩ := hcol_swap h₁.1 h₁.2
      exact absurd (L.col_injective c (hval.symm.trans heq)) fun h ↦ h₂ ⟨h ▸ hr₀, h₁.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
        ite_eq_left_of_eq_true _ _ (eq_true h₂)] at heq
      obtain ⟨r₀, hr₀, hval⟩ := hcol_swap h₂.1 h₂.2
      exact absurd (L.col_injective c (heq.trans hval)) fun h ↦ h₁ ⟨h ▸ hr₀, h₂.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
        ite_eq_right_of_eq_false _ _ (eq_false h₂)] at heq
      exact L.col_injective c heq

private noncomputable def thetaHalfSwitch {m : ℕ} (hm : 0 < m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ fixedLatinSquares (thetaHalf m))
    (s b : Fin m) : LatinSquare (Fin (2 * m)) :=
  LatinSquare.ofIsLatinRectangle (thetaHalfSwitchTable_isLatinRectangle hm hL s b)

private lemma thetaHalfSwitch_mem_fixedLatinSquares {m : ℕ} (hm : 0 < m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ fixedLatinSquares (thetaHalf m)) (s b : Fin m) :
    thetaHalfSwitch hm hL s b ∈ fixedLatinSquares (thetaHalf m) := by
  classical
  have hstep := (mem_fixedLatinSquares_thetaHalf_iff L).mp hL
  rw [mem_fixedLatinSquares_thetaHalf_iff]
  intro r c
  change thetaHalfSwitchTable hm L s b r (halfShift m c) =
    halfShift m (thetaHalfSwitchTable hm L s b r c)
  have hiff : (halfShift m c = ⟨b.val, by omega⟩ ∨
      halfShift m c = halfShift m ⟨b.val, by omega⟩) ↔
      (c = ⟨b.val, by omega⟩ ∨ c = halfShift m ⟨b.val, by omega⟩) :=
    ⟨fun h ↦ h.elim (fun e ↦ Or.inr (by rw [← e, halfShift_halfShift]))
        (fun e ↦ Or.inl ((halfShift m).injective e)),
      fun h ↦ h.elim (fun e ↦ Or.inr (e ▸ rfl))
        (fun e ↦ Or.inl (by rw [e, halfShift_halfShift]))⟩
  simp only [thetaHalfSwitchTable, hiff]
  split_ifs <;> simp [hstep]

private lemma thetaHalfSwitch_ne {m : ℕ} (hm : 0 < m)
    {L : LatinSquare (Fin (2 * m))} (hL : L ∈ fixedLatinSquares (thetaHalf m)) (s b : Fin m) :
    thetaHalfSwitch hm hL s b ≠ L := by
  classical
  intro heq
  have hval := congrFun (congrFun (congrArg LatinSquare.toFun heq)
    (thetaHalfRow hm L s b)) ⟨b.val, by omega⟩
  change thetaHalfSwitchTable hm L s b (thetaHalfRow hm L s b) ⟨b.val, by omega⟩ =
    L (thetaHalfRow hm L s b) ⟨b.val, by omega⟩ at hval
  simp only [thetaHalfSwitchTable, true_or, true_and, ↓reduceIte] at hval
  exact halfShift_ne_self hm _ hval

/-- Every `L ∈ fixedLatinSquares (thetaHalf m)` has `m ^ 2 ≤ scsTheta (thetaHalf m) L`, because
`L` decomposes into `m ^ 2` pairwise-disjoint `thetaHalf m`-invariant `2 × 2` intercalates. -/
theorem sq_le_scsTheta_thetaHalf (m : ℕ) {L : LatinSquare (Fin (2 * m))}
    (hL : L ∈ fixedLatinSquares (thetaHalf m)) :
    m ^ 2 ≤ scsTheta (thetaHalf m) L := by
  classical
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simp
  obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta hL
  rw [← hcnt, LatinSquare.filledCellCount_def]
  have hU := (isThetaCriticalSet_iff.mp (mem_thetaCriticalSets_iff.mp hP)).1
  have hhit : ∀ p : Fin m × Fin m, ∃ rc ∈ LatinSquare.filledCells P,
      (rc.1 = thetaHalfRow hm L p.1 p.2 ∨ rc.1 = thetaHalfRowPartner hm L p.1 p.2) ∧
      (rc.2 = ⟨p.2.val, by omega⟩ ∨ rc.2 = halfShift m ⟨p.2.val, by omega⟩) := by
    rintro ⟨s, b⟩
    by_contra hnone; push Not at hnone
    have hExt : PartialExtends P (thetaHalfSwitch hm hL s b) := fun r c val hval ↦ by
      have hmem : (r, c) ∈ LatinSquare.filledCells P :=
        LatinSquare.mem_filledCells_iff.mpr (by simp [hval])
      have hLval := (isThetaCompletableTo_iff.mp
        (isUniquelyThetaCompletableTo_iff.mp hU).1).2.2 r c val hval
      change thetaHalfSwitchTable hm L s b r c = val
      dsimp only [thetaHalfSwitchTable]
      split_ifs with hcond
      · exact absurd hcond.2 (by simpa using hnone (r, c) hmem hcond.1)
      · exact hLval
    exact thetaHalfSwitch_ne hm hL s b
      ((isUniquelyThetaCompletableTo_iff.mp hU).2 _
        (thetaHalfSwitch_mem_fixedLatinSquares hm hL s b) hExt)
  choose f hf_mem hf_loc using hhit
  have hinj : Function.Injective f := by
    rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ hfeq
    have hloc₁ := hf_loc (s₁, b₁)
    have hloc₂ := hfeq ▸ hf_loc (s₂, b₂)
    have hb : b₁ = b₂ := by
      rcases hloc₁.2 with h1 | h1 <;> rcases hloc₂.2 with h2 | h2
      · exact Fin.ext (Fin.mk.inj (h1.symm.trans h2))
      · exact absurd (h1.symm.trans h2) (halfShift_eq_or_ne_lt b₁ b₂)
      · exact absurd (h2.symm.trans h1) (halfShift_eq_or_ne_lt b₂ b₁)
      · exact Fin.ext (Fin.mk.inj ((halfShift m).injective (h1.symm.trans h2)))
    subst hb
    have hcol : ∀ r, r = thetaHalfRow hm L s₁ b₁ ∨ r = thetaHalfRowPartner hm L s₁ b₁ →
        L r ⟨b₁.val, by omega⟩ = ⟨s₁.val, by omega⟩ ∨
        L r ⟨b₁.val, by omega⟩ = halfShift m ⟨s₁.val, by omega⟩ := by
      rintro r (rfl | rfl)
      · exact Or.inl (thetaHalfRow_spec hm L s₁ b₁)
      · exact Or.inr (thetaHalfRowPartner_spec hm L s₁ b₁)
    have hv₁ := hcol _ hloc₁.1
    have hv₂ : L (f (s₁, b₁)).1 ⟨b₁.val, by omega⟩ = ⟨s₂.val, by omega⟩ ∨
        L (f (s₁, b₁)).1 ⟨b₁.val, by omega⟩ = halfShift m ⟨s₂.val, by omega⟩ := by
      rcases hloc₂.1 with h | h <;> rw [h]
      · exact Or.inl (thetaHalfRow_spec hm L s₂ b₁)
      · exact Or.inr (thetaHalfRowPartner_spec hm L s₂ b₁)
    have hs : s₁ = s₂ := by
      rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
      · exact Fin.ext (Fin.mk.inj (h1.symm.trans h2))
      · exact absurd (h1.symm.trans h2) (halfShift_eq_or_ne_lt s₁ s₂)
      · exact absurd (h2.symm.trans h1) (halfShift_eq_or_ne_lt s₂ s₁)
      · exact Fin.ext (Fin.mk.inj ((halfShift m).injective (h1.symm.trans h2)))
    subst hs; rfl
  have hcard := Finset.card_le_card_of_injOn f (s := Finset.univ) (fun p _ ↦ hf_mem p)
    (fun p _ q _ h ↦ hinj h)
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using hcard

/-- Exact evaluation `scsThetaOrder (2 * m) (thetaHalf m) = m ^ 2` for every `m : ℕ`. -/
theorem scsThetaOrder_two_mul_thetaHalf (m : ℕ) :
    scsThetaOrder (2 * m) (thetaHalf m) = m ^ 2 := by
  have hmem := backCirculant_mem_fixedLatinSquares_thetaHalf m
  have hle : scsThetaOrder (2 * m) (thetaHalf m) ≤ m ^ 2 := by
    rw [scsThetaOrder_def]
    calc
      sInf ((scsTheta (thetaHalf m)) '' fixedLatinSquares (thetaHalf m))
          ≤ scsTheta (thetaHalf m) (LatinSquare.backCirculant (2 * m)) :=
          Nat.sInf_le ⟨_, hmem, rfl⟩
      _ ≤ (LatinSquare.backCirculant (2 * m)).scs := scsTheta_le_scs hmem
      _ ≤ m ^ 2 := LatinSquare.scs_backCirculant_two_mul_le m
  have hge : m ^ 2 ≤ scsThetaOrder (2 * m) (thetaHalf m) := by
    rw [scsThetaOrder_def]
    refine le_csInf ⟨_, _, hmem, rfl⟩ ?_
    rintro _ ⟨L, hL, rfl⟩
    exact sq_le_scsTheta_thetaHalf m hL
  exact le_antisymm hle hge

/-- Equivalence between Proposition 2.5's order-level inequality on `(thetaHalf m, k = 0)` and
`LatinSquare.EvenNelderCriticalSetConjecture`. -/
theorem prop25_orderLevel_thetaHalf_iff_evenNelder :
    (∀ m : ℕ,
      scsThetaOrder (2 * m) (thetaHalf m) ≤ scsThetaOrder (2 * m) (thetaHalf m ^ 0)) ↔
      LatinSquare.EvenNelderCriticalSetConjecture := by
  rw [LatinSquare.evenNelderCriticalSetConjecture_iff_ge]
  refine forall_congr' fun m ↦ ?_
  rw [scsThetaOrder_two_mul_thetaHalf m, pow_zero, scsThetaOrder_one_eq_scsOrder]

/-- Unconditional validity of Proposition 2.5's order-level inequality across all `(n, Θ, k)`
implies the open 1977 `LatinSquare.EvenNelderCriticalSetConjecture`. -/
theorem prop25_orderLevel_implies_evenNelder
    (hprop : ∀ (n : ℕ) (Θ : Paratopism (Fin n)) (k : ℕ),
      (fixedLatinSquares Θ).Nonempty → scsThetaOrder n Θ ≤ scsThetaOrder n (Θ ^ k)) :
    LatinSquare.EvenNelderCriticalSetConjecture :=
  prop25_orderLevel_thetaHalf_iff_evenNelder.mp fun m ↦
    hprop (2 * m) (thetaHalf m) 0 ⟨_, backCirculant_mem_fixedLatinSquares_thetaHalf m⟩

/-- Assuming `LatinSquare.EvenNelderCriticalSetConjecture`, Proposition 2.5's order-level
inequality holds for `thetaHalf m` at every exponent `k : ℕ`. -/
theorem scsThetaOrder_two_mul_thetaHalf_le_pow_of_evenNelder
    (hNelder : LatinSquare.EvenNelderCriticalSetConjecture) (m k : ℕ) :
    scsThetaOrder (2 * m) (thetaHalf m) ≤ scsThetaOrder (2 * m) (thetaHalf m ^ k) := by
  rw [LatinSquare.evenNelderCriticalSetConjecture_iff] at hNelder
  rw [scsThetaOrder_two_mul_thetaHalf m]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hpow : thetaHalf m ^ (j + j) = 1 := by
      rw [← two_mul, pow_mul, thetaHalf_sq, one_pow]
    rw [hpow, scsThetaOrder_one_eq_scsOrder, hNelder m]
  · have hpow : thetaHalf m ^ (2 * j + 1) = thetaHalf m := by
      rw [pow_add, pow_mul, thetaHalf_sq, one_pow, one_mul, pow_one]
    rw [hpow, scsThetaOrder_two_mul_thetaHalf m]

/-! ### Orbit bound and Algorithm 1 (`Sizes`) (Lemma 2.7 & Algorithm 1) -/

/-- Every element of a $\Theta$-orbit generates the exact same $\Theta$-orbit. -/
theorem entryOrbit_eq_of_mem {α : Type*} [Finite α] {Θ : Paratopism α}
    {e x : Fin 3 → α} (hx : x ∈ entryOrbit Θ e) : entryOrbit Θ x = entryOrbit Θ e := by
  obtain ⟨k, hk⟩ := mem_entryOrbit_iff_exists_nat.mp hx
  have hpos : 0 < orderOf Θ := orderOf_pos Θ
  ext y
  rw [mem_entryOrbit_iff_exists_nat, mem_entryOrbit_iff_exists_nat]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + k, by rw [pow_add, mul_smul, hk]⟩
  · rintro ⟨m, rfl⟩
    have hm_le : k ≤ m + k * orderOf Θ := by
      calc
        k = k * 1 := (mul_one k).symm
        _ ≤ k * orderOf Θ := Nat.mul_le_mul_left k hpos
        _ ≤ m + k * orderOf Θ := Nat.le_add_left _ _
    refine ⟨m + k * orderOf Θ - k, ?_⟩
    rw [← hk, ← mul_smul, ← pow_add, show m + k * orderOf Θ - k + k = m + k * orderOf Θ by omega,
      pow_add, mul_comm k (orderOf Θ), pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

/-- Every $\Theta$-critical set `P` of $L \in \mathcal{L}(\Theta)$ contains at most one entry
from each $\Theta$-orbit (`entryOrbit Θ` is injective on `partialTripleSet P`). -/
theorem injOn_entryOrbit_of_mem_thetaCriticalSets {α : Type*}
    {Θ : Paratopism α} {L : LatinSquare α} {P : α → α → Option α}
    (hP : P ∈ thetaCriticalSets Θ L) :
    Set.InjOn (entryOrbit Θ) (partialTripleSet P) := by
  classical
  have hCrit : IsThetaCriticalSet Θ P L := mem_thetaCriticalSets_iff.mp hP
  obtain ⟨hU, hEr⟩ := isThetaCriticalSet_iff_eraseCell.mp hCrit
  obtain ⟨_, hUniq⟩ := isUniquelyThetaCompletableTo_iff.mp hU
  intro e₁ he₁ e₂ he₂ horb
  by_contra hne
  have he₁P : P (e₁ 0) (e₁ 1) = some (e₁ 2) := mem_partialTripleSet_iff.mp he₁
  have he₂P : P (e₂ 0) (e₂ 1) = some (e₂ 2) := mem_partialTripleSet_iff.mp he₂
  have hcell_ne : (e₁ 0, e₁ 1) ≠ (e₂ 0, e₂ 1) := fun hrc ↦ by
    rcases Prod.mk.inj hrc with ⟨h0, h1⟩
    exact hne (finThree_ext h0 h1 (Option.some.inj (he₁P.symm.trans (h0 ▸ h1 ▸ he₂P))))
  obtain ⟨L', hL'Θ, hneL', hExt'⟩ := hEr (e₂ 0) (e₂ 1) (by simp [he₂P])
  have he₁L' : e₁ ∈ L'.tripleSet :=
    hExt' (e₁ 0) (e₁ 1) (e₁ 2) (by rwa [LatinSquare.eraseCell_ne _ hcell_ne])
  have he₂L' : L' (e₂ 0) (e₂ 1) = e₂ 2 :=
    entryOrbit_subset_tripleSet hL'Θ he₁L' (horb ▸ self_mem_entryOrbit Θ e₂)
  have hPExtL' : PartialExtends P L' := fun r c s hrs ↦ by
    by_cases hrc : (r, c) = (e₂ 0, e₂ 1)
    · rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
      exact Option.some.inj (hrs.symm.trans he₂P) ▸ he₂L'
    · exact hExt' r c s (by rwa [LatinSquare.eraseCell_ne _ hrc])
  exact hneL' (hUniq L' hL'Θ hPExtL')

/-- Each orbit `O ∈ entryOrbits Θ L` contains at most one entry triple of any
$P \in \mathrm{CS}_\Theta(L)$. -/
theorem ncard_inter_entryOrbit_le_one {α : Type*} [Finite α] {Θ : Paratopism α}
    {L : LatinSquare α} {P : α → α → Option α} (hP : P ∈ thetaCriticalSets Θ L)
    {O : Set (Fin 3 → α)} (hO : O ∈ entryOrbits Θ L) :
    (partialTripleSet P ∩ O).ncard ≤ 1 := by
  by_cases hne : (partialTripleSet P ∩ O).Nonempty
  · obtain ⟨e, heP, heO⟩ := hne
    obtain ⟨e₀, _, rfl⟩ := mem_entryOrbits_iff.mp hO
    have heOrb : entryOrbit Θ e = entryOrbit Θ e₀ := entryOrbit_eq_of_mem heO
    have hsub : partialTripleSet P ∩ entryOrbit Θ e₀ ⊆ {e} := by
      intro x ⟨hxP, hxO⟩
      have hxOrb : entryOrbit Θ x = entryOrbit Θ e :=
        (entryOrbit_eq_of_mem hxO).trans heOrb.symm
      exact injOn_entryOrbit_of_mem_thetaCriticalSets hP hxP heP hxOrb
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton e)).trans_eq (Set.ncard_singleton e)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Every $P \in \mathrm{CS}_\Theta(L)$ has size at most `(entryOrbits Θ L).ncard`. -/
theorem filledCellCount_le_ncard_entryOrbits_of_mem {α : Type*} [Fintype α]
    {Θ : Paratopism α} {L : LatinSquare α} {P : α → α → Option α}
    (hP : P ∈ thetaCriticalSets Θ L) :
    LatinSquare.filledCellCount P ≤ (entryOrbits Θ L).ncard := by
  have hExt : PartialExtends P L :=
    partialExtends_of_isThetaCriticalSet (mem_thetaCriticalSets_iff.mp hP)
  have hsub : (entryOrbit Θ) '' partialTripleSet P ⊆ entryOrbits Θ L := by
    rintro _ ⟨e, he, rfl⟩
    exact mem_entryOrbits_iff.mpr ⟨e, partialExtends_iff_partialTripleSet_subset.mp hExt he, rfl⟩
  rw [filledCellCount_eq_ncard_partialTripleSet,
    ← (injOn_entryOrbit_of_mem_thetaCriticalSets hP).ncard_image]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- For every $L \in \mathcal{L}(\Theta)$, `scsTheta Θ L ≤ lcsTheta Θ L`. -/
theorem scsTheta_le_lcsTheta {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) :
    scsTheta Θ L ≤ lcsTheta Θ L := by
  obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_scsTheta hL
  rw [← hcnt]
  exact filledCellCount_le_lcsTheta hP

/-- For every $L \in \mathcal{L}(\Theta)$, $\mathrm{lcs}_\Theta(L) \le |\mathrm{Orb}_\Theta(L)|$. -/
theorem lcsTheta_le_ncard_entryOrbits {α : Type*} [Fintype α] {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) :
    lcsTheta Θ L ≤ (entryOrbits Θ L).ncard := by
  obtain ⟨P, hP, hcnt⟩ := exists_mem_thetaCriticalSets_filledCellCount_eq_lcsTheta hL
  rw [← hcnt]
  exact filledCellCount_le_ncard_entryOrbits_of_mem hP

private lemma isPartialOrthogonalArray3_subset_tripleSet {α : Type*} {L : LatinSquare α}
    {S : Set (Fin 3 → α)} (hS : S ⊆ L.tripleSet) :
    IsPartialOrthogonalArray3 S := by
  have hL : IsPartialOrthogonalArray3 L.tripleSet := by
    rw [← partialTripleSet_some L, ← isPartialLatinSquare_iff_isPartialOrthogonalArray3]
    exact L.isLatinRectangle.isPartialLatinSquare_some
  rw [isPartialOrthogonalArray3_iff] at hL ⊢
  exact fun i j hij e₁ he₁ e₂ he₂ ↦ hL i j hij e₁ (hS he₁) e₂ (hS he₂)

private lemma partialExtends_partialOfTripleSet_iff_orbit_union {α : Type*}
    {Θ : Paratopism α} {L : LatinSquare α} {S : Set (Fin 3 → α)} (hS : S ⊆ L.tripleSet)
    {L' : LatinSquare α} (hL' : L' ∈ fixedLatinSquares Θ) :
    PartialExtends (partialOfTripleSet S) L' ↔
      (⋃ O ∈ (entryOrbit Θ) '' S, O) ⊆ L'.tripleSet := by
  have hPTS : partialTripleSet (partialOfTripleSet S) = S :=
    (isPartialOrthogonalArray3_subset_tripleSet hS).partialTripleSet_partialOfTripleSet
  rw [partialExtends_iff_partialTripleSet_subset, hPTS, Set.biUnion_image]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ h (Set.mem_biUnion he (self_mem_entryOrbit Θ e))⟩
  rw [Set.mem_iUnion₂] at he
  obtain ⟨x, hxS, hxOrb⟩ := he
  exact entryOrbit_subset_tripleSet hL' (h hxS) hxOrb

private lemma eraseCell_partialOfTripleSet {α : Type*} [DecidableEq α] {L : LatinSquare α}
    {S : Set (Fin 3 → α)} (hS : S ⊆ L.tripleSet) {r c s : α} (he : ![r, c, s] ∈ S) :
    LatinSquare.eraseCell (partialOfTripleSet S) r c =
      partialOfTripleSet (S \ {![r, c, s]}) := by
  have hOA : IsPartialOrthogonalArray3 S := isPartialOrthogonalArray3_subset_tripleSet hS
  have hOA' : IsPartialOrthogonalArray3 (S \ {![r, c, s]}) :=
    isPartialOrthogonalArray3_subset_tripleSet (Set.sdiff_subset.trans hS)
  have hPTS : partialTripleSet (partialOfTripleSet S) = S := hOA.partialTripleSet_partialOfTripleSet
  apply partialTripleSet_injective
  rw [hOA'.partialTripleSet_partialOfTripleSet]
  ext x
  rw [mem_partialTripleSet_iff, LatinSquare.eraseCell_apply, Set.mem_sdiff,
    Set.mem_singleton_iff]
  split_ifs with hrc
  · simp only [false_iff, not_and, Classical.not_not]
    intro hxS
    refine finThree_ext hrc.1 hrc.2 ?_
    have h1 := mem_partialTripleSet_iff.mp (hPTS ▸ he)
    have h2 := mem_partialTripleSet_iff.mp (hPTS ▸ hxS)
    rw [hrc.1, hrc.2] at h2
    exact Option.some.inj (h2.symm.trans h1)
  · rw [← mem_partialTripleSet_iff, hPTS]
    exact ⟨fun hxS ↦ ⟨hxS, fun hEq ↦ hrc ⟨congrFun hEq 0, congrFun hEq 1⟩⟩, fun h ↦ h.1⟩

private lemma partialOfTripleSet_mem_thetaCriticalSets_of_orbit_image_eq {α : Type*}
    {Θ : Paratopism α} {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ)
    {S₁ S₂ : Set (Fin 3 → α)} (hS₁ : S₁ ⊆ L.tripleSet) (hS₂ : S₂ ⊆ L.tripleSet)
    (hinj₁ : Set.InjOn (entryOrbit Θ) S₁) (hinj₂ : Set.InjOn (entryOrbit Θ) S₂)
    (himg : (entryOrbit Θ) '' S₁ = (entryOrbit Θ) '' S₂) :
    partialOfTripleSet S₁ ∈ thetaCriticalSets Θ L ↔
      partialOfTripleSet S₂ ∈ thetaCriticalSets Θ L := by
  classical
  have hUniq_iff : ∀ {A B : Set (Fin 3 → α)}, A ⊆ L.tripleSet → B ⊆ L.tripleSet →
      (entryOrbit Θ) '' A = (entryOrbit Θ) '' B →
      (IsUniquelyThetaCompletableTo Θ (partialOfTripleSet A) L ↔
        IsUniquelyThetaCompletableTo Θ (partialOfTripleSet B) L) := by
    intro A B hA hB hAB
    have hA_pts : partialTripleSet (partialOfTripleSet A) = A :=
      (isPartialOrthogonalArray3_subset_tripleSet hA).partialTripleSet_partialOfTripleSet
    have hB_pts : partialTripleSet (partialOfTripleSet B) = B :=
      (isPartialOrthogonalArray3_subset_tripleSet hB).partialTripleSet_partialOfTripleSet
    have hA_ext : PartialExtends (partialOfTripleSet A) L :=
      partialExtends_iff_partialTripleSet_subset.mpr (hA_pts.le.trans hA)
    have hB_ext : PartialExtends (partialOfTripleSet B) L :=
      partialExtends_iff_partialTripleSet_subset.mpr (hB_pts.le.trans hB)
    have hA_pls : IsPartialLatinSquare (partialOfTripleSet A) :=
      (isPartialOrthogonalArray3_subset_tripleSet hA).isPartialLatinSquare_partialOfTripleSet
    have hB_pls : IsPartialLatinSquare (partialOfTripleSet B) :=
      (isPartialOrthogonalArray3_subset_tripleSet hB).isPartialLatinSquare_partialOfTripleSet
    simp only [isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff, hA_pls, hB_pls, hL,
      hA_ext, hB_ext, true_and]
    constructor <;> intro h L' hL' hExt'
    · apply h L' hL'
      rw [partialExtends_partialOfTripleSet_iff_orbit_union hA hL', hAB,
        ← partialExtends_partialOfTripleSet_iff_orbit_union hB hL']
      exact hExt'
    · apply h L' hL'
      rw [partialExtends_partialOfTripleSet_iff_orbit_union hB hL', ← hAB,
        ← partialExtends_partialOfTripleSet_iff_orbit_union hA hL']
      exact hExt'
  have hErase_iff : ∀ {A B : Set (Fin 3 → α)}, A ⊆ L.tripleSet → B ⊆ L.tripleSet →
      Set.InjOn (entryOrbit Θ) A → Set.InjOn (entryOrbit Θ) B →
      (entryOrbit Θ) '' A = (entryOrbit Θ) '' B →
      (∀ r c, (partialOfTripleSet A r c).isSome →
        ∃ L', L' ∈ fixedLatinSquares Θ ∧ L' ≠ L ∧
          PartialExtends (LatinSquare.eraseCell (partialOfTripleSet A) r c) L') →
      (∀ r c, (partialOfTripleSet B r c).isSome →
        ∃ L', L' ∈ fixedLatinSquares Θ ∧ L' ≠ L ∧
          PartialExtends (LatinSquare.eraseCell (partialOfTripleSet B) r c) L') := by
    intro A B hA hB hinjA hinjB hAB hErA r c hrc
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
    have hPTSB : partialTripleSet (partialOfTripleSet B) = B :=
      (isPartialOrthogonalArray3_subset_tripleSet hB).partialTripleSet_partialOfTripleSet
    have heB : ![r, c, s] ∈ B := hPTSB ▸ mem_partialTripleSet_iff.mpr hs
    have horbMem : entryOrbit Θ ![r, c, s] ∈ (entryOrbit Θ) '' A := hAB ▸ ⟨_, heB, rfl⟩
    obtain ⟨eA, heA, hOrbEq⟩ := horbMem
    have hPTSA : partialTripleSet (partialOfTripleSet A) = A :=
      (isPartialOrthogonalArray3_subset_tripleSet hA).partialTripleSet_partialOfTripleSet
    have heA' : ![eA 0, eA 1, eA 2] ∈ A :=
      (finThree_ext rfl rfl rfl : ![eA 0, eA 1, eA 2] = eA) ▸ heA
    have heA_pts : eA ∈ partialTripleSet (partialOfTripleSet A) := hPTSA.symm ▸ heA
    have hrcA : (partialOfTripleSet A (eA 0) (eA 1)).isSome :=
      Option.isSome_iff_exists.mpr ⟨eA 2, mem_partialTripleSet_iff.mp heA_pts⟩
    obtain ⟨L', hL'Θ, hneL', hExtA'⟩ := hErA (eA 0) (eA 1) hrcA
    refine ⟨L', hL'Θ, hneL', ?_⟩
    rw [eraseCell_partialOfTripleSet hA heA'] at hExtA'
    rw [eraseCell_partialOfTripleSet hB heB]
    have hDiffImg : (entryOrbit Θ) '' (B \ {![r, c, s]}) =
        (entryOrbit Θ) '' (A \ {![eA 0, eA 1, eA 2]}) := by
      have h1 : (entryOrbit Θ) '' (B \ {![r, c, s]}) =
          ((entryOrbit Θ) '' B) \ {entryOrbit Θ ![r, c, s]} := by
        rw [hinjB.image_sdiff,
          Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr heB),
          Set.image_singleton]
      have h2 : (entryOrbit Θ) '' (A \ {![eA 0, eA 1, eA 2]}) =
          ((entryOrbit Θ) '' A) \ {entryOrbit Θ eA} := by
        have hEqeA : ![eA 0, eA 1, eA 2] = eA := finThree_ext rfl rfl rfl
        rw [hEqeA, hinjA.image_sdiff,
          Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr heA),
          Set.image_singleton]
      rw [h1, h2, hAB, hOrbEq]
    rw [partialExtends_partialOfTripleSet_iff_orbit_union (Set.sdiff_subset.trans hB) hL'Θ,
      hDiffImg,
      ← partialExtends_partialOfTripleSet_iff_orbit_union (Set.sdiff_subset.trans hA) hL'Θ]
    exact hExtA'
  simp only [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff_eraseCell]
  exact ⟨fun ⟨hU, hEr⟩ ↦ ⟨(hUniq_iff hS₁ hS₂ himg).mp hU,
      hErase_iff hS₁ hS₂ hinj₁ hinj₂ himg hEr⟩,
    fun ⟨hU, hEr⟩ ↦ ⟨(hUniq_iff hS₁ hS₂ himg).mpr hU,
      hErase_iff hS₂ hS₁ hinj₂ hinj₁ himg.symm hEr⟩⟩

/-- An orbit transversal `E` of `L` under `Θ`: a finite set of entries of `L` containing
exactly one representative from each $\Theta$-orbit in `entryOrbits Θ L`. -/
def IsOrbitTransversal {α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (E : Finset (Fin 3 → α)) : Prop :=
  (E : Set (Fin 3 → α)) ⊆ L.tripleSet ∧
    Set.InjOn (entryOrbit Θ) (E : Set (Fin 3 → α)) ∧
    (entryOrbit Θ) '' (E : Set (Fin 3 → α)) = entryOrbits Θ L

lemma isOrbitTransversal_def {α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (E : Finset (Fin 3 → α)) :
    IsOrbitTransversal Θ L E =
      ((E : Set (Fin 3 → α)) ⊆ L.tripleSet ∧
        Set.InjOn (entryOrbit Θ) (E : Set (Fin 3 → α)) ∧
        (entryOrbit Θ) '' (E : Set (Fin 3 → α)) = entryOrbits Θ L) := by rfl

/-- Every finite Latin square `L` admits an orbit transversal `E` under `Θ`. -/
theorem exists_isOrbitTransversal {α : Type*} [Finite α] (Θ : Paratopism α)
    (L : LatinSquare α) :
    ∃ E : Finset (Fin 3 → α), IsOrbitTransversal Θ L E := by
  classical
  have hfin : (entryOrbits Θ L).Finite := Set.toFinite _
  let F : Finset (Set (Fin 3 → α)) := hfin.toFinset
  let rep : F → (Fin 3 → α) := fun O ↦
    Classical.choose (mem_entryOrbits_iff.mp (hfin.mem_toFinset.mp O.2))
  have hrep_spec : ∀ O : F, rep O ∈ L.tripleSet ∧ entryOrbit Θ (rep O) = O.1 := fun O ↦
    Classical.choose_spec (mem_entryOrbits_iff.mp (hfin.mem_toFinset.mp O.2))
  refine ⟨Finset.univ.image rep, ?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at he
    obtain ⟨O, rfl⟩ := he
    exact (hrep_spec O).1
  · intro e₁ he₁ e₂ he₂ hEq
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at he₁ he₂
    obtain ⟨O₁, rfl⟩ := he₁
    obtain ⟨O₂, rfl⟩ := he₂
    have hOeq : O₁ = O₂ := Subtype.ext ((hrep_spec O₁).2.symm.trans (hEq.trans (hrep_spec O₂).2))
    rw [hOeq]
  · ext O
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨O', rfl⟩
      rw [(hrep_spec O').2]
      exact hfin.mem_toFinset.mp O'.2
    · intro hO
      exact ⟨⟨O, hfin.mem_toFinset.mpr hO⟩, (hrep_spec ⟨O, hfin.mem_toFinset.mpr hO⟩).2⟩

/-- Any orbit transversal `E` of `L` under `Θ` has cardinality `(entryOrbits Θ L).ncard`. -/
theorem card_eq_ncard_entryOrbits_of_isOrbitTransversal {α : Type*}
    {Θ : Paratopism α} {L : LatinSquare α} {E : Finset (Fin 3 → α)}
    (hE : IsOrbitTransversal Θ L E) :
    E.card = (entryOrbits Θ L).ncard := by
  rw [← Set.ncard_coe_finset, ← hE.2.1.ncard_image, hE.2.2]

/-- Sizes of $\Theta$-critical sets discovered by scanning all subsets `S ⊆ E` of an orbit
transversal `E` (including the empty subset of size `0`). -/
noncomputable def alg1Sizes {α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (E : Finset (Fin 3 → α)) : Finset ℕ := by
  classical
  exact (E.powerset.filter fun (S : Finset (Fin 3 → α)) ↦
    partialOfTripleSet (S : Set (Fin 3 → α)) ∈ thetaCriticalSets Θ L).image Finset.card

/-- Positive-size scan over nonempty subsets `S ⊆ E` (`0 < S.card`) of an orbit
transversal `E`. -/
noncomputable def alg1PosSizes {α : Type*} (Θ : Paratopism α) (L : LatinSquare α)
    (E : Finset (Fin 3 → α)) : Finset ℕ :=
  (alg1Sizes Θ L E).filter (0 < ·)

@[simp, grind =]
lemma mem_alg1PosSizes_iff {α : Type*} {Θ : Paratopism α} {L : LatinSquare α}
    {E : Finset (Fin 3 → α)} {k : ℕ} :
    k ∈ alg1PosSizes Θ L E ↔ k ∈ alg1Sizes Θ L E ∧ 0 < k := by
  rw [alg1PosSizes, Finset.mem_filter]

/-- Soundness and completeness of the orbit-transversal size scan: on any orbit transversal `E` of
$L \in \mathcal{L}(\Theta)$, `(alg1Sizes Θ L E : Set ℕ)` equals `criticalSetSizeSpectrum Θ L`. -/
theorem coe_alg1Sizes_eq_criticalSetSizeSpectrum {α : Type*} [Fintype α]
    {Θ : Paratopism α} {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ)
    {E : Finset (Fin 3 → α)} (hE : IsOrbitTransversal Θ L E) :
    (alg1Sizes Θ L E : Set ℕ) = criticalSetSizeSpectrum Θ L := by
  classical
  ext k
  simp only [Finset.mem_coe, alg1Sizes, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powerset, mem_criticalSetSizeSpectrum_iff]
  constructor
  · rintro ⟨S, ⟨hSE, hScrit⟩, rfl⟩
    refine ⟨partialOfTripleSet (S : Set (Fin 3 → α)), hScrit, ?_⟩
    have hS_sub : (S : Set (Fin 3 → α)) ⊆ L.tripleSet := (Finset.coe_subset.mpr hSE).trans hE.1
    rw [filledCellCount_eq_ncard_partialTripleSet,
      (isPartialOrthogonalArray3_subset_tripleSet hS_sub).partialTripleSet_partialOfTripleSet,
      Set.ncard_coe_finset]
  · rintro ⟨P, hP, rfl⟩
    let S : Finset (Fin 3 → α) :=
      E.filter fun e ↦ entryOrbit Θ e ∈ (entryOrbit Θ) '' partialTripleSet P
    have hSE : S ⊆ E := Finset.filter_subset _ _
    have hS_sub : (S : Set (Fin 3 → α)) ⊆ L.tripleSet := (Finset.coe_subset.mpr hSE).trans hE.1
    have hP_sub : partialTripleSet P ⊆ L.tripleSet :=
      partialExtends_iff_partialTripleSet_subset.mp
        (partialExtends_of_isThetaCriticalSet (mem_thetaCriticalSets_iff.mp hP))
    have himg : (entryOrbit Θ) '' (S : Set (Fin 3 → α)) =
        (entryOrbit Θ) '' partialTripleSet P := by
      ext O
      simp only [Set.mem_image, Finset.coe_filter, Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨e, ⟨_, heOrb⟩, rfl⟩
        exact heOrb
      · rintro ⟨x, hxP, rfl⟩
        have hxO : entryOrbit Θ x ∈ entryOrbits Θ L :=
          mem_entryOrbits_iff.mpr ⟨x, hP_sub hxP, rfl⟩
        rw [← hE.2.2] at hxO
        obtain ⟨e, heE, heEq⟩ := hxO
        exact ⟨e, ⟨heE, heEq ▸ ⟨x, hxP, rfl⟩⟩, heEq⟩
    have hinjS : Set.InjOn (entryOrbit Θ) (S : Set (Fin 3 → α)) :=
      hE.2.1.mono (Finset.coe_subset.mpr hSE)
    have hinjP : Set.InjOn (entryOrbit Θ) (partialTripleSet P) :=
      injOn_entryOrbit_of_mem_thetaCriticalSets hP
    have hScrit : partialOfTripleSet (S : Set (Fin 3 → α)) ∈ thetaCriticalSets Θ L := by
      rw [partialOfTripleSet_mem_thetaCriticalSets_of_orbit_image_eq hL hS_sub hP_sub hinjS hinjP
        himg, partialOfTripleSet_partialTripleSet]
      exact hP
    have hcard : S.card = LatinSquare.filledCellCount P := by
      rw [filledCellCount_eq_ncard_partialTripleSet, ← hinjP.ncard_image, ← himg,
        hinjS.ncard_image, Set.ncard_coe_finset]
    exact ⟨S, ⟨hSE, hScrit⟩, hcard⟩

/-- Whenever the empty partial array is not $\Theta$-critical (e.g. whenever `L` is not the sole
member of `fixedLatinSquares Θ`), the positive loop `alg1PosSizes` agrees with `alg1Sizes`. -/
theorem alg1PosSizes_eq_alg1Sizes_of_not_empty {α : Type*} [Finite α] {Θ : Paratopism α}
    {L : LatinSquare α} (hL : L ∈ fixedLatinSquares Θ) {E : Finset (Fin 3 → α)}
    (hE : IsOrbitTransversal Θ L E)
    (h0 : ¬ IsThetaCriticalSet Θ (fun _ _ ↦ none) L) :
    alg1PosSizes Θ L E = alg1Sizes Θ L E := by
  cases nonempty_fintype α
  refine Finset.filter_true_of_mem fun k hk ↦ Nat.pos_of_ne_zero fun hk0 ↦ h0 ?_
  subst hk0
  have hspec : (0 : ℕ) ∈ criticalSetSizeSpectrum Θ L := by
    rw [← coe_alg1Sizes_eq_criticalSetSizeSpectrum hL hE]
    exact hk
  obtain ⟨P, hP, hcnt⟩ := mem_criticalSetSizeSpectrum_iff.mp hspec
  have hPnone : P = fun _ _ ↦ none := by
    rw [LatinSquare.filledCellCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem] at hcnt
    funext r c
    cases hrc : P r c with
    | none => rfl
    | some s =>
      exact absurd (LatinSquare.mem_filledCells_iff.mpr (by simp [hrc])) (hcnt (r, c))
  exact hPnone ▸ mem_thetaCriticalSets_iff.mp hP

end Papers.arxiv_2609_21532
