module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# Interleaved Sequence and Almost-Sure Grid Discrepancy Bound

This module formalizes the interleaved random construction on the torus
$\mathbb{T} = \mathrm{UnitAddCircle}$ and the almost-sure grid discrepancy estimate from
Section 2 (Lemma 2.2, `\label{discrepancy}`) of Tang and Zhou (`arXiv:2607.10773v2`), proved
under standard Lean axioms:

- **Interleaved construction**: defines `interleavedSeq γ y` by $x_{2k-1} = y_k$ and
  $x_{2k} = y_k + \gamma$ for $k \ge 1$ ($x_0 = 0$), and proves deterministically that
  `interleavedSeq γ y` fails `CircleHasInhomPPC` at shift $\gamma$.
- **Closed grid intervals**: defines `gridInterval M i k`, establishes measurability, computes
  `volume.real (gridInterval M i k) = k / M` for $k < M$, proves disjointness under
  $+\gamma$ when $k / M < \|\gamma\|$, and records integer-index periodicity modulo $M$.
- **Grid mesh and pair set**: defines `gridMesh s ε δ N` and `gridPairs s ε δ N`, proving
  positivity, mesh-size upper bounds, and polynomial cardinality bounds.
- **Almost-sure grid discrepancy (Lemma 2.2)**: proves via independent pair grouping,
  Bennett's/Bernstein's inequality, and the first Borel--Cantelli lemma that for i.i.d. uniform
  random variables on `UnitAddCircle`, almost surely for all sufficiently large $N$ and all
  $p \in \mathrm{gridPairs}(s, \varepsilon, \delta, N)$, the count discrepancy is strictly
  bounded by $(3\varepsilon / 4) N^{1 - \delta}$.

## Main declarations

- `Papers.«arxiv-2607.10773».interleavedSeq`,
  `Papers.«arxiv-2607.10773».not_circleHasInhomPPC_interleavedSeq`
- `Papers.«arxiv-2607.10773».gridInterval`, `Papers.«arxiv-2607.10773».volume_real_gridInterval`,
  `Papers.«arxiv-2607.10773».disjoint_gridInterval_add_shift`,
  `Papers.«arxiv-2607.10773».gridInterval_periodic_add`
- `Papers.«arxiv-2607.10773».gridMesh`, `Papers.«arxiv-2607.10773».gridPairs`,
  `Papers.«arxiv-2607.10773».card_gridPairs_le`
- `Papers.«arxiv-2607.10773».ae_grid_discrepancy`

## Source correspondence

- Section 2 (Interleaved construction): `interleavedSeq`, `interleavedSeq_odd`,
  `interleavedSeq_even`, `not_circleHasInhomPPC_interleavedSeq`.
- Section 2 (Grid intervals and Lemma 2.2, `\label{discrepancy}`): `gridInterval`, `gridMesh`,
  `gridPairs`, `ae_grid_discrepancy`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2607_10773

/-! ### Interleaved Sequence Construction and Deterministic Failure of `CircleHasInhomPPC` -/

/-- Interleaved sequence $x_{2k-1} = y_k$, $x_{2k} = y_k + \gamma$ ($k \ge 1$, $x_0 = 0$)
on $\mathbb{T} = \mathrm{UnitAddCircle}$. -/
noncomputable def interleavedSeq (γ : UnitAddCircle) (y : ℕ → UnitAddCircle) (n : ℕ) :
    UnitAddCircle :=
  if n = 0 then 0 else if n % 2 = 1 then y ((n + 1) / 2) else y (n / 2) + γ

/-- Definitional unfolding of `interleavedSeq`. -/
theorem interleavedSeq_def (γ : UnitAddCircle) (y : ℕ → UnitAddCircle) (n : ℕ) :
    interleavedSeq γ y n =
      if n = 0 then 0 else if n % 2 = 1 then y ((n + 1) / 2) else y (n / 2) + γ := by
  rfl

/-- Odd-indexed terms of `interleavedSeq`: $x_{2k-1} = y_k$ for $k \ge 1$. -/
theorem interleavedSeq_odd (γ : UnitAddCircle) (y : ℕ → UnitAddCircle) {k : ℕ} (hk : 1 ≤ k) :
    interleavedSeq γ y (2 * k - 1) = y k := by
  have hne : 2 * k - 1 ≠ 0 := by omega
  have hmod : (2 * k - 1) % 2 = 1 := by omega
  have hdiv : (2 * k - 1 + 1) / 2 = k := by omega
  rw [interleavedSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_left_iff.mpr fun h ↦ absurd hmod h, hdiv]

/-- Even-indexed terms of `interleavedSeq`: $x_{2k} = y_k + \gamma$ for $k \ge 1$. -/
theorem interleavedSeq_even (γ : UnitAddCircle) (y : ℕ → UnitAddCircle) {k : ℕ} (hk : 1 ≤ k) :
    interleavedSeq γ y (2 * k) = y k + γ := by
  have hne : 2 * k ≠ 0 := by omega
  have hmod : (2 * k) % 2 ≠ 1 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  rw [interleavedSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hmod, hdiv]

/-- For every $\gamma \in \mathbb{T}$ and sequence $y : \mathbb{N} \to \mathbb{T}$,
the interleaved sequence `interleavedSeq γ y` fails `CircleHasInhomPPC` at shift $\gamma$. -/
theorem not_circleHasInhomPPC_interleavedSeq (γ : UnitAddCircle) (y : ℕ → UnitAddCircle) :
    ¬ CircleHasInhomPPC (interleavedSeq γ y) γ := by
  intro hppc
  have hev : ∀ᶠ M : ℕ in atTop,
      (((Finset.Icc 1 M).offDiag.filter fun p ↦
        ‖interleavedSeq γ y p.1 - interleavedSeq γ y p.2 - γ‖ ≤ (1 / 8 : ℝ) / (M : ℝ)).card :
          ℝ) / (M : ℝ) < 1 / 2 :=
    (hppc (1 / 8) (by norm_num)).eventually_lt_const (by norm_num : 2 * ((1 : ℝ) / 8) < 1 / 2)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max M₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hlt := hM₀ (2 * N) ((le_max_left M₀ 1).trans (by omega))
  have hinj : Function.Injective (fun k : ℕ ↦ (2 * k, 2 * k - 1)) := by
    intro k₁ k₂ h; have h1 : 2 * k₁ = 2 * k₂ := congrArg Prod.fst h; omega
  have himg : (Finset.Icc 1 N).image (fun k : ℕ ↦ (2 * k, 2 * k - 1)) ⊆
      (Finset.Icc 1 (2 * N)).offDiag.filter fun p ↦
        ‖interleavedSeq γ y p.1 - interleavedSeq γ y p.2 - γ‖ ≤
          (1 / 8 : ℝ) / ((2 * N : ℕ) : ℝ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩
    rw [interleavedSeq_even γ y hk.1, interleavedSeq_odd γ y hk.1,
      show y k + γ - y k - γ = 0 by abel, norm_zero]
    positivity
  have hcard :
      N ≤ ((Finset.Icc 1 (2 * N)).offDiag.filter fun p ↦
        ‖interleavedSeq γ y p.1 - interleavedSeq γ y p.2 - γ‖ ≤
          (1 / 8 : ℝ) / ((2 * N : ℕ) : ℝ)).card :=
    calc N = (Finset.Icc 1 N).card := by simp
      _ = ((Finset.Icc 1 N).image (fun k : ℕ ↦ (2 * k, 2 * k - 1))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card himg
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hden : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  have hcardR := (Nat.cast_le (α := ℝ)).mpr hcard
  have hhalf : (1 / 2 : ℝ) = (N : ℝ) / ((2 * N : ℕ) : ℝ) := by
    have h2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [h2N]; field_simp [hNpos.ne']
  have hge := hhalf ▸ div_le_div_of_nonneg_right hcardR hden.le
  linarith

/-! ### Closed Grid Intervals on `UnitAddCircle` -/

/-- Closed grid interval $[(i / M) \bmod 1, ((i + k) / M) \bmod 1]$ on `UnitAddCircle`. -/
noncomputable def gridInterval (M i k : ℕ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Set.Icc ((i : ℝ) / M) (((i + k : ℕ) : ℝ) / M)

/-- Definitional unfolding of `gridInterval`. -/
theorem gridInterval_def (M i k : ℕ) :
    gridInterval M i k =
      ((↑) : ℝ → UnitAddCircle) '' Set.Icc ((i : ℝ) / M) (((i + k : ℕ) : ℝ) / M) := by
  rfl

/-- Every `gridInterval M i k` is compact and hence Borel measurable. -/
theorem measurableSet_gridInterval (M i k : ℕ) : MeasurableSet (gridInterval M i k) := by
  rw [gridInterval_def]
  exact (isCompact_Icc.image (AddCircle.continuous_mk' (p := (1 : ℝ)))).isClosed.measurableSet

/-- The normalized Haar measure of `gridInterval M i k` is $k / M$ whenever $1 \le M$ and
$k < M$. -/
theorem volume_real_gridInterval {M i k : ℕ} (hM : 1 ≤ M) (hk : k < M) :
    volume.real (gridInterval M i k) = (k : ℝ) / M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let a : ℝ := (i : ℝ) / M - 1 / (2 * (M : ℝ))
  let u : ℝ := (i : ℝ) / M
  let v : ℝ := ((i + k : ℕ) : ℝ) / M
  have hau : a < u := by
    dsimp only [a, u]
    have hpos : 0 < 1 / (2 * (M : ℝ)) := by positivity
    linarith
  have hk_le : (k : ℝ) ≤ (M : ℝ) - 1 := by
    have : (k : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hk
    rwa [Nat.cast_sub hM, Nat.cast_one] at this
  have hva : v ≤ a + 1 := by
    dsimp only [a, v]; push_cast
    have hdiv : ((i : ℝ) + (k : ℝ)) / M = (i : ℝ) / M + (k : ℝ) / M := add_div _ _ _
    have h1 : (k : ℝ) / M ≤ ((M : ℝ) - 1) / M := div_le_div_of_nonneg_right hk_le hMpos.le
    have h2 : ((M : ℝ) - 1) / M = 1 - 1 / (M : ℝ) := by field_simp [hMpos.ne']
    have h3 : 1 / (2 * (M : ℝ)) < 1 / (M : ℝ) := by
      rw [one_div_lt_one_div (by positivity) hMpos]; linarith
    linarith
  have hsub : Set.Icc u v ⊆ Set.Ioc a (a + 1) := fun _ hx ↦ ⟨hau.trans_le hx.1, hx.2.trans hva⟩
  have hpre :
      ((↑) : ℝ → UnitAddCircle) ⁻¹' gridInterval M i k ∩ Set.Ioc a (a + 1) = Set.Icc u v := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, gridInterval_def]
    refine ⟨?_, fun hx ↦ ⟨⟨x, hx, rfl⟩, hsub hx⟩⟩
    rintro ⟨⟨y, hy, hyx⟩, hx⟩
    have heq : x = y := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx (hsub hy)).mp hyx.symm
    rwa [heq]
  have hvol := AddCircle.add_projection_respects_measure (T := (1 : ℝ)) a
    (measurableSet_gridInterval M i k)
  change volume (gridInterval M i k) =
    volume (((↑) : ℝ → UnitAddCircle) ⁻¹' gridInterval M i k ∩ Set.Ioc a (a + 1)) at hvol
  rw [hpre, Real.volume_Icc] at hvol
  rw [measureReal_def, hvol]
  have huv : 0 ≤ v - u := by
    dsimp only [u, v]; push_cast; rw [← sub_div, add_sub_cancel_left]; positivity
  rw [ENNReal.toReal_ofReal huv]
  dsimp only [u, v]; push_cast; field_simp [hMpos.ne']; ring

private lemma norm_coe_unitAddCircle_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le t 0

/-- If $1 \le M$ and $k / M < \|\gamma\|$, then `gridInterval M i k` and
`gridInterval M i k - γ` are disjoint. -/
theorem disjoint_gridInterval_add_shift {γ : UnitAddCircle} {M i k : ℕ} (hM : 1 ≤ M)
    (hk : (k : ℝ) / M < ‖γ‖) {x : UnitAddCircle} (hx : x ∈ gridInterval M i k) :
    x + γ ∉ gridInterval M i k := by
  intro hxγ
  rw [gridInterval_def] at hx hxγ
  rcases hx with ⟨u, hu, rfl⟩
  rcases hxγ with ⟨v, hv, hvu⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hγ_eq : γ = ((v - u : ℝ) : UnitAddCircle) := by rw [AddCircle.coe_sub, hvu]; abel
  have hnorm : ‖γ‖ ≤ |v - u| := hγ_eq ▸ norm_coe_unitAddCircle_le_abs (v - u)
  have hdiff : |v - u| ≤ (k : ℝ) / M := by
    have hlen : (((i + k : ℕ) : ℝ) / M - (i : ℝ) / M) = (k : ℝ) / M := by
      push_cast; field_simp [hMpos.ne']; ring
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hlen]
  linarith

/-- Shifting an integer-endpoint closed interval on $\mathbb{R}$ maps modulo $1$ to the
canonical `gridInterval` with remainder index `(j % M).toNat`. -/
theorem gridInterval_periodic_add {M k : ℕ} (hM : 1 ≤ M) (j : ℤ) :
    ((↑) : ℝ → UnitAddCircle) '' Set.Icc ((j : ℝ) / M) (((j + k : ℤ) : ℝ) / M) =
      gridInterval M ((j % (M : ℤ)).toNat) k := by
  have hMposZ : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let q : ℤ := j / (M : ℤ)
  let r : ℕ := (j % (M : ℤ)).toNat
  have hr_eq : (r : ℤ) = j % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hMposZ.ne')
  have hj_eq : j = (M : ℤ) * q + (r : ℤ) := by
    rw [hr_eq]; exact (Int.mul_ediv_add_emod j (M : ℤ)).symm
  have hj_real : (j : ℝ) / M = (r : ℝ) / M + (q : ℝ) := by
    have hjR : (j : ℝ) = (M : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hj_eq
    rw [hjR]; field_simp [hMposR.ne']; ring
  have hjk_real : ((j + k : ℤ) : ℝ) / M = ((r + k : ℕ) : ℝ) / M + (q : ℝ) := by
    have hjkR : ((j + k : ℤ) : ℝ) = (M : ℝ) * (q : ℝ) + ((r + k : ℕ) : ℝ) := by
      exact_mod_cast (show j + (k : ℤ) = (M : ℤ) * q + ((r + k : ℕ) : ℤ) by
        push_cast; linarith [hj_eq])
    rw [hjkR]; field_simp [hMposR.ne']; ring
  have hper : ((q : ℝ) : UnitAddCircle) = 0 := by
    rw [show (q : ℝ) = q • (1 : ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [gridInterval_def]
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - (q : ℝ), ⟨by linarith [hx.1, hj_real], by linarith [hx.2, hjk_real]⟩,
      by rw [AddCircle.coe_sub, hper, sub_zero]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + (q : ℝ), ⟨by linarith [hx.1, hj_real], by linarith [hx.2, hjk_real]⟩,
      by rw [AddCircle.coe_add, hper, add_zero]⟩

/-! ### Grid Mesh and Pair Set -/

/-- Mesh parameter $M_N = \lceil N^\delta / ((\varepsilon / (8 s)) \cdot s) \rceil$ for
partitioning $\mathbb{T}$. -/
noncomputable def gridMesh (s ε δ : ℝ) (N : ℕ) : ℕ :=
  ⌈(N : ℝ) ^ δ / ((ε / (8 * s)) * s)⌉₊

/-- Definitional unfolding of `gridMesh`. -/
theorem gridMesh_def (s ε δ : ℝ) (N : ℕ) :
    gridMesh s ε δ N = ⌈(N : ℝ) ^ δ / ((ε / (8 * s)) * s)⌉₊ := by
  rfl

/-- Index pairs $(i, k)$ parametrizing `gridInterval (gridMesh s ε δ N) i k` with
$0 \le i < M_N$ and $k / M_N \le 2 s / N^\delta$. -/
noncomputable def gridPairs (s ε δ : ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (gridMesh s ε δ N) ×ˢ
    Finset.range (⌊2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ⌋₊ + 1)

/-- Definitional unfolding of `gridPairs`. -/
theorem gridPairs_def (s ε δ : ℝ) (N : ℕ) :
    gridPairs s ε δ N =
      Finset.range (gridMesh s ε δ N) ×ˢ
        Finset.range (⌊2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ⌋₊ + 1) := by
  rfl

/-- For $s > 0$, $\varepsilon > 0$, and $N \ge 1$, `gridMesh s ε δ N` is strictly positive. -/
theorem gridMesh_pos {s ε δ : ℝ} (hs : 0 < s) (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    0 < gridMesh s ε δ N := by
  rw [gridMesh_def, Nat.ceil_pos]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact div_pos (Real.rpow_pos_of_pos hNpos δ) (by positivity)

/-- Mesh step bound: $1 / M_N \le \varepsilon / (8 N^\delta)$ for $s > 0$, $\varepsilon > 0$,
and $N \ge 1$. -/
theorem inv_gridMesh_le {s ε δ : ℝ} (hs : 0 < s) (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    ((gridMesh s ε δ N : ℝ))⁻¹ ≤ ε / (8 * (N : ℝ) ^ δ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNδ : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hceil : (N : ℝ) ^ δ / ((ε / (8 * s)) * s) ≤ (gridMesh s ε δ N : ℝ) := by
    rw [gridMesh_def]; exact Nat.le_ceil _
  rw [show (N : ℝ) ^ δ / ((ε / (8 * s)) * s) = 8 * (N : ℝ) ^ δ / ε by
    field_simp [hs.ne', hε.ne']] at hceil
  simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < 8 * (N : ℝ) ^ δ / ε) hceil

/-- Membership characterization for `gridPairs s ε δ N`. -/
@[simp]
theorem mem_gridPairs_iff {s ε δ : ℝ} {N : ℕ} {p : ℕ × ℕ} :
    p ∈ gridPairs s ε δ N ↔
      p.1 < gridMesh s ε δ N ∧ p.2 ≤ ⌊2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ⌋₊ := by
  rw [gridPairs_def, Finset.mem_product, Finset.mem_range, Finset.mem_range, Nat.lt_succ_iff]

/-- Bounds on $(i, k) \in \mathrm{gridPairs}(s, \varepsilon, \delta, N)$. -/
theorem mem_gridPairs_bounds {s ε δ : ℝ} {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ gridPairs s ε δ N) :
    p.1 < gridMesh s ε δ N ∧ p.2 ≤ ⌊2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ⌋₊ :=
  mem_gridPairs_iff.mp hp

/-- Polynomial upper bound on the cardinality of `gridPairs s ε δ N` for $N \ge 1$ and
$\delta \ge 0$. -/
theorem card_gridPairs_le {s ε δ : ℝ} (hs : 0 < s) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) :
    ((gridPairs s ε δ N).card : ℝ) ≤
      (8 / ε + 1) * (2 * s * (8 / ε + 1) + 1) * (N : ℝ) ^ δ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNδ1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ
  have hNδpos : (0 : ℝ) < (N : ℝ) ^ δ := lt_of_lt_of_le zero_lt_one hNδ1
  have hM_lt : (gridMesh s ε δ N : ℝ) < 8 * (N : ℝ) ^ δ / ε + 1 := by
    rw [gridMesh_def]
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) ^ δ / ((ε / (8 * s)) * s))
    have hrew : (N : ℝ) ^ δ / ((ε / (8 * s)) * s) = 8 * (N : ℝ) ^ δ / ε := by
      field_simp [hs.ne', hε.ne']
    linarith
  have hM_le : (gridMesh s ε δ N : ℝ) ≤ (8 / ε + 1) * (N : ℝ) ^ δ := by
    have : 8 * (N : ℝ) ^ δ / ε + (N : ℝ) ^ δ = (8 / ε + 1) * (N : ℝ) ^ δ := by ring
    linarith
  have hK_le :
      ((⌊2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ⌋₊ + 1 : ℕ) : ℝ) ≤
        2 * s * (8 / ε + 1) + 1 := by
    push_cast
    have hfl : (⌊2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ⌋₊ : ℝ) ≤
        2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ := Nat.floor_le (by positivity)
    have hdiv : 2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ ≤ 2 * s * (8 / ε + 1) := by
      rw [div_le_iff₀ hNδpos]; nlinarith [hs.le, hM_le]
    linarith
  rw [gridPairs_def, Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
  calc
    (gridMesh s ε δ N : ℝ) *
        ((⌊2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ⌋₊ + 1 : ℕ) : ℝ)
      ≤ ((8 / ε + 1) * (N : ℝ) ^ δ) * (2 * s * (8 / ε + 1) + 1) :=
        mul_le_mul hM_le hK_le (by positivity) (by positivity)
    _ = (8 / ε + 1) * (2 * s * (8 / ε + 1) + 1) * (N : ℝ) ^ δ := by ring

/-! ### Almost-Sure Grid Discrepancy Bound (Lemma 2.2) -/

private noncomputable def pairStepFn (I : Set UnitAddCircle) (γ : UnitAddCircle)
    (q : ℝ) (m n : ℕ) : UnitAddCircle → ℝ :=
  if n = 0 then fun _ ↦ 0
  else if n - 1 < m then fun y ↦
    I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ) - 2 * q
  else if n - 1 = m then fun y ↦
    I.indicator (fun _ ↦ (1 : ℝ)) y - q
  else fun _ ↦ 0

private lemma measurable_pairStepFn {I : Set UnitAddCircle} (hI : MeasurableSet I)
    (γ : UnitAddCircle) (q : ℝ) (m n : ℕ) : Measurable (pairStepFn I γ q m n) := by
  dsimp only [pairStepFn]
  split_ifs
  · exact measurable_const
  · exact ((measurable_const.indicator hI).add
      ((measurable_const.indicator hI).comp (measurable_id.add_const γ))).sub measurable_const
  · exact (measurable_const.indicator hI).sub measurable_const
  · exact measurable_const

private lemma abs_pairStepFn_le_two {I : Set UnitAddCircle} {γ : UnitAddCircle} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1 / 2)
    (hdisj : ∀ y : UnitAddCircle, y ∈ I → y + γ ∉ I) (m n : ℕ) (y : UnitAddCircle) :
    |pairStepFn I γ q m n y| ≤ 2 := by
  dsimp only [pairStepFn]
  split_ifs
  · norm_num
  · have h01 : 0 ≤ I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ) ∧
        I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ) ≤ 1 := by
      by_cases hy : y ∈ I
      · simp [Set.indicator_of_mem hy, Set.indicator_of_notMem (hdisj y hy)]
      · by_cases hyγ : y + γ ∈ I
        · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem hyγ]
        · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hyγ]
    rw [abs_le]; constructor <;> linarith [h01.1, h01.2, hq0, hq1]
  · have h0 : 0 ≤ I.indicator (fun _ ↦ (1 : ℝ)) y :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h1 : I.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := by
      by_cases hy : y ∈ I <;> simp [hy]
    rw [abs_le]; constructor <;> linarith [hq0, hq1]
  · norm_num

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν :=
  (integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hg.aestronglyMeasurable)).symm.trans (by rw [hf.map_eq])

private lemma integral_indicator_fun_one {I : Set UnitAddCircle} (hI : MeasurableSet I) :
    (∫ y : UnitAddCircle, I.indicator (fun _ ↦ (1 : ℝ)) y) = volume.real I :=
  integral_indicator_one hI

private lemma integral_const_unitAddCircle (c : ℝ) : (∫ _ : UnitAddCircle, c) = c := by
  rw [integral_const, measureReal_def, UnitAddCircle.measure_univ, ENNReal.toReal_one, one_smul]

private lemma integrable_indicator_one_add {I : Set UnitAddCircle} (hI : MeasurableSet I)
    (γ : UnitAddCircle) :
    Integrable (fun y : UnitAddCircle ↦ I.indicator (fun _ ↦ (1 : ℝ)) (y + γ)) volume :=
  Integrable.of_bound
    ((measurable_const.indicator hI).comp (measurable_id.add_const γ)).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by by_cases hy : y + γ ∈ I <;> simp [hy])

private lemma integral_indicator_one_add {I : Set UnitAddCircle} (hI : MeasurableSet I)
    (γ : UnitAddCircle) :
    (∫ y : UnitAddCircle, I.indicator (fun _ ↦ (1 : ℝ)) (y + γ)) = volume.real I :=
  (integral_comp_measurePreserving (measurePreserving_add_right volume γ)
    (measurable_const.indicator hI)).trans (integral_indicator_fun_one hI)

private lemma integral_pairStepFn_eq_zero {I : Set UnitAddCircle} (hI : MeasurableSet I)
    (γ : UnitAddCircle) (m n : ℕ) :
    ∫ y : UnitAddCircle, pairStepFn I γ (volume.real I) m n y = 0 := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hint : Integrable (fun y : UnitAddCircle ↦ I.indicator (fun _ ↦ (1 : ℝ)) y) volume :=
    (integrable_const (1 : ℝ)).indicator hI
  have hint_s := integrable_indicator_one_add hI γ
  have hint_sum : Integrable (fun y : UnitAddCircle ↦
      I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ)) volume :=
    hint.add hint_s
  dsimp only [pairStepFn]
  split_ifs <;> dsimp only
  · exact integral_zero _ _
  · rw [integral_sub hint_sum (integrable_const _), integral_add hint hint_s,
      integral_indicator_fun_one hI, integral_indicator_one_add hI γ, integral_const_unitAddCircle]
    ring
  · rw [integral_sub hint (integrable_const _), integral_indicator_fun_one hI,
      integral_const_unitAddCircle, sub_self]
  · exact integral_zero _ _

private lemma integral_pairStepFn_sq_le {I : Set UnitAddCircle} (hI : MeasurableSet I)
    {γ : UnitAddCircle} (hdisj : ∀ y : UnitAddCircle, y ∈ I → y + γ ∉ I) (m j : ℕ) :
    ∫ y : UnitAddCircle, (pairStepFn I γ (volume.real I) m (j + 1) y) ^ 2 ≤
      if j < m then 2 * volume.real I else volume.real I := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hint : Integrable (fun y : UnitAddCircle ↦ I.indicator (fun _ ↦ (1 : ℝ)) y) volume :=
    (integrable_const (1 : ℝ)).indicator hI
  have hint_s := integrable_indicator_one_add hI γ
  have hint_sum : Integrable (fun y : UnitAddCircle ↦
      I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ)) volume :=
    hint.add hint_s
  dsimp only [pairStepFn]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  split_ifs with hjm hjeq <;> dsimp only
  · have hS_sq : ∀ y : UnitAddCircle,
        (I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ)) ^ 2 =
          I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ) := by
      intro y; by_cases hy : y ∈ I
      · simp [Set.indicator_of_mem hy, Set.indicator_of_notMem (hdisj y hy)]
      · by_cases hyγ : y + γ ∈ I
        · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem hyγ]
        · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hyγ]
    have heq : (fun y : UnitAddCircle ↦
          (I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ) -
            2 * volume.real I) ^ 2) =
        fun y : UnitAddCircle ↦
          (1 - 4 * volume.real I) *
            (I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ)) +
            4 * (volume.real I) ^ 2 := by
      ext y; have hsq := hS_sq y; nlinarith [hsq]
    have hint_mul : Integrable (fun y : UnitAddCircle ↦ (1 - 4 * volume.real I) *
        (I.indicator (fun _ ↦ (1 : ℝ)) y + I.indicator (fun _ ↦ (1 : ℝ)) (y + γ))) volume :=
      hint_sum.const_mul _
    rw [heq, integral_add hint_mul (integrable_const _), integral_const_mul,
      integral_add hint hint_s, integral_indicator_fun_one hI, integral_indicator_one_add hI γ,
      integral_const_unitAddCircle]
    nlinarith [sq_nonneg (volume.real I)]
  · have heq : (fun y : UnitAddCircle ↦
          (I.indicator (fun _ ↦ (1 : ℝ)) y - volume.real I) ^ 2) =
        fun y : UnitAddCircle ↦
          (1 - 2 * volume.real I) * I.indicator (fun _ ↦ (1 : ℝ)) y + (volume.real I) ^ 2 := by
      ext y; by_cases hy : y ∈ I <;> simp [hy]; ring
    have hint_mul : Integrable (fun y : UnitAddCircle ↦
        (1 - 2 * volume.real I) * I.indicator (fun _ ↦ (1 : ℝ)) y) volume :=
      hint.const_mul _
    rw [heq, integral_add hint_mul (integrable_const _), integral_const_mul,
      integral_indicator_fun_one hI, integral_const_unitAddCircle]
    nlinarith [sq_nonneg (volume.real I)]
  · simp only [zero_pow (by norm_num : 2 ≠ 0), integral_zero]
    positivity

private lemma sum_Icc_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * m), f n = ∑ j ∈ Finset.range m, (f (2 * j + 1) + f (2 * j + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc 1 (2 * (m + 1)) =
        insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : 2 * m + 2 ∉ insert (2 * m + 1) (Finset.Icc 1 (2 * m)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot1 : 2 * m + 1 ∉ Finset.Icc 1 (2 * m) := by simp only [Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih, Finset.sum_range_succ]; ring

private lemma interleaved_discrepancy_eq_sum (γ : UnitAddCircle) (I : Set UnitAddCircle)
    (q : ℝ) (N : ℕ) (ω : ℕ → UnitAddCircle) :
    (((@Finset.filter ℕ (fun n ↦ interleavedSeq γ ω n ∈ I) (Classical.decPred _)
        (Finset.Icc 1 N)).card : ℝ) - (N : ℝ) * q) =
      ∑ j ∈ Finset.range (N / 2 + N % 2), pairStepFn I γ q (N / 2) (j + 1) (ω (j + 1)) := by
  classical
  let m : ℕ := N / 2
  let r : ℕ := N % 2
  have hN_eq : 2 * m + r = N := Nat.div_add_mod N 2
  have hr_cases : r = 0 ∨ r = 1 := by have := Nat.mod_lt N (by norm_num : 0 < 2); omega
  have hcard_eq :
      (((@Finset.filter ℕ (fun n ↦ interleavedSeq γ ω n ∈ I) (Classical.decPred _)
          (Finset.Icc 1 N)).card : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, I.indicator (fun _ ↦ (1 : ℝ)) (interleavedSeq γ ω n) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [Set.indicator_apply]
  have hsum_even_odd :
      ∑ j ∈ Finset.range m,
        (I.indicator (fun _ ↦ (1 : ℝ)) (interleavedSeq γ ω (2 * j + 1)) +
          I.indicator (fun _ ↦ (1 : ℝ)) (interleavedSeq γ ω (2 * j + 2))) =
        ∑ j ∈ Finset.range m,
          (I.indicator (fun _ ↦ (1 : ℝ)) (ω (j + 1)) +
            I.indicator (fun _ ↦ (1 : ℝ)) (ω (j + 1) + γ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * j + 1 = 2 * (j + 1) - 1 by omega, show 2 * j + 2 = 2 * (j + 1) by omega,
      interleavedSeq_odd γ ω (by omega), interleavedSeq_even γ ω (by omega)]
  have hpre :
      (∑ j ∈ Finset.range m, pairStepFn I γ q m (j + 1) (ω (j + 1))) =
        (∑ j ∈ Finset.range m,
          (I.indicator (fun _ ↦ (1 : ℝ)) (ω (j + 1)) +
            I.indicator (fun _ ↦ (1 : ℝ)) (ω (j + 1) + γ))) - (m : ℝ) * (2 * q) := by
    have heq : (∑ j ∈ Finset.range m, pairStepFn I γ q m (j + 1) (ω (j + 1))) =
        ∑ j ∈ Finset.range m, (I.indicator (fun _ ↦ (1 : ℝ)) (ω (j + 1)) +
          I.indicator (fun _ ↦ (1 : ℝ)) (ω (j + 1) + γ) - 2 * q) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; dsimp only [pairStepFn]; simp [hj]
    rw [heq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hcard_eq]
  change _ - (N : ℝ) * q = ∑ j ∈ Finset.range (m + r), pairStepFn I γ q m (j + 1) (ω (j + 1))
  rcases hr_cases with hr0 | hr1
  · rw [show N = 2 * m by omega, show m + r = m by omega, sum_Icc_two_mul, hsum_even_odd, hpre]
    push_cast; ring
  · have hsplit : Finset.Icc 1 (2 * m + 1) = insert (2 * m + 1) (Finset.Icc 1 (2 * m)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 2 * m + 1 ∉ Finset.Icc 1 (2 * m) := by simp only [Finset.mem_Icc]; omega
    have hlast : interleavedSeq γ ω (2 * m + 1) = ω (m + 1) := by
      rw [show 2 * m + 1 = 2 * (m + 1) - 1 by omega, interleavedSeq_odd γ ω (by omega)]
    have hlast_step : pairStepFn I γ q m (m + 1) (ω (m + 1)) =
        I.indicator (fun _ ↦ (1 : ℝ)) (ω (m + 1)) - q := by
      dsimp only [pairStepFn]; simp
    rw [show N = 2 * m + 1 by omega, show m + r = m + 1 by omega, hsplit,
      Finset.sum_insert hnot, sum_Icc_two_mul, hsum_even_odd, hlast, Finset.sum_range_succ,
      hlast_step, hpre]
    push_cast; ring

private lemma pair_tail_bound {γ : UnitAddCircle} {δ s ε : ℝ} (hs : 0 < s)
    (hε0 : 0 < ε) (hε2 : ε < 2 * s) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 2 * s / (N : ℝ) ^ δ < ‖γ‖) {p : ℕ × ℕ} (hp : p ∈ gridPairs s ε δ N) :
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)).real
        {ω : ℕ → UnitAddCircle |
          (3 * ε / 4) * (N : ℝ) ^ (1 - δ) ≤
            |((@Finset.filter ℕ
                (fun n ↦ interleavedSeq γ ω n ∈ gridInterval (gridMesh s ε δ N) p.1 p.2)
                (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) -
              (N : ℝ) * volume.real (gridInterval (gridMesh s ε δ N) p.1 p.2)|} ≤
      2 * Real.exp (-((3 * ε / 4) ^ 2 / (6 * s)) * (N : ℝ) ^ (1 - δ)) := by
  classical
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let P : Measure (ℕ → UnitAddCircle) :=
    Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)
  have hM : 1 ≤ gridMesh s ε δ N := gridMesh_pos hs hε0 hN
  have hMpos : (0 : ℝ) < (gridMesh s ε δ N : ℝ) := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNδpos : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hγ_norm : ‖γ‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (x := γ) (p := (1 : ℝ)) one_ne_zero
  have hk_div : (p.2 : ℝ) / (gridMesh s ε δ N : ℝ) ≤ 2 * s / (N : ℝ) ^ δ := by
    have hfl : (p.2 : ℝ) ≤ 2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ :=
      (by exact_mod_cast (mem_gridPairs_bounds hp).2 :
        (p.2 : ℝ) ≤ (⌊2 * s * (gridMesh s ε δ N : ℝ) / (N : ℝ) ^ δ⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    rw [div_le_div_iff₀ hMpos hNδpos]
    linarith [(le_div_iff₀ hNδpos).mp hfl]
  have hk_lt_norm : (p.2 : ℝ) / (gridMesh s ε δ N : ℝ) < ‖γ‖ := hk_div.trans_lt hsmall
  have hk_lt_M : p.2 < gridMesh s ε δ N :=
    by exact_mod_cast (div_lt_one hMpos).mp (show (p.2 : ℝ) / (gridMesh s ε δ N : ℝ) < 1 by
      linarith [hk_lt_norm, hγ_norm])
  let I : Set UnitAddCircle := gridInterval (gridMesh s ε δ N) p.1 p.2
  let q : ℝ := volume.real I
  have hI_meas : MeasurableSet I := measurableSet_gridInterval (gridMesh s ε δ N) p.1 p.2
  have hq_eq : q = (p.2 : ℝ) / (gridMesh s ε δ N : ℝ) := volume_real_gridInterval hM hk_lt_M
  have hq_nonneg : 0 ≤ q := by rw [hq_eq]; positivity
  have hq_half : q < 1 / 2 := by linarith [hq_eq, hk_lt_norm, hγ_norm]
  have hdisj : ∀ y : UnitAddCircle, y ∈ I → y + γ ∉ I :=
    fun y hy ↦ disjoint_gridInterval_add_shift hM hk_lt_norm hy
  let m : ℕ := N / 2
  let r : ℕ := N % 2
  let T : ℕ → (ℕ → UnitAddCircle) → ℝ := fun j ω ↦ pairStepFn I γ q m (j + 1) (ω (j + 1))
  let idx : Finset ℕ := Finset.range (m + r)
  have hf_meas : ∀ n : ℕ, Measurable (pairStepFn I γ q m n) :=
    fun n ↦ measurable_pairStepFn hI_meas γ q m n
  have h_indep : iIndepFun T P := (iIndepFun_infinitePi hf_meas).precomp Nat.succ_injective
  have hT_meas : ∀ j : ℕ, Measurable (T j) := fun j ↦ (hf_meas (j + 1)).comp (measurable_pi_apply _)
  have hT_bd : ∀ (j : ℕ) (ω : ℕ → UnitAddCircle), |T j ω| ≤ 2 :=
    fun j ω ↦ abs_pairStepFn_le_two hq_nonneg hq_half hdisj m (j + 1) (ω (j + 1))
  have hT_memLp : ∀ j : ℕ, MemLp (T j) 2 P :=
    fun j ↦ MemLp.of_bound (hT_meas j).aestronglyMeasurable 2 (ae_of_all _ (hT_bd j))
  have hmp : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → UnitAddCircle ↦ ω (j + 1)) P volume :=
    fun j ↦ ⟨measurable_pi_apply (j + 1),
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (volume : Measure UnitAddCircle)) (j + 1)⟩
  have hT_mean : ∀ j : ℕ, P[T j] = 0 := fun j ↦
    (integral_comp_measurePreserving (hmp j) (hf_meas (j + 1))).trans
      (integral_pairStepFn_eq_zero hI_meas γ m (j + 1))
  have hT_var_le : ∀ j ∈ idx, ∫ ω, (T j ω) ^ 2 ∂P ≤ if j < m then 2 * q else q := fun j _ ↦
    (integral_comp_measurePreserving (hmp j) ((hf_meas (j + 1)).pow_const 2)).trans_le
      (integral_pairStepFn_sq_le hI_meas hdisj m j)
  let v : ℝ := ∑ j ∈ idx, ∫ ω, (T j ω) ^ 2 ∂P
  have hv_le : v ≤ 2 * s * (N : ℝ) ^ (1 - δ) := by
    have hr_cases : r = 0 ∨ r = 1 := by have := Nat.mod_lt N (by norm_num : 0 < 2); omega
    have hN_eq : 2 * m + r = N := Nat.div_add_mod N 2
    have hm_sum : (∑ j ∈ Finset.range m, if j < m then 2 * q else q) = (m : ℝ) * (2 * q) := by
      have heq : (∑ j ∈ Finset.range m, if j < m then 2 * q else q) =
          ∑ _j ∈ Finset.range m, (2 * q) := Finset.sum_congr rfl fun j hj ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h
      rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_val : (∑ j ∈ idx, if j < m then 2 * q else q) = (N : ℝ) * q := by
      rcases hr_cases with hr0 | hr1
      · rw [show idx = Finset.range m by simp [idx, hr0], hm_sum,
          show (N : ℝ) = 2 * (m : ℝ) by exact_mod_cast (by omega : N = 2 * m)]; ring
      · rw [show idx = Finset.range (m + 1) by simp [idx, hr1], Finset.sum_range_succ,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl m), hm_sum,
          show (N : ℝ) = 2 * (m : ℝ) + 1 by exact_mod_cast (by omega : N = 2 * m + 1)]; ring
    have hv_Nq : v ≤ (N : ℝ) * q := (Finset.sum_le_sum hT_var_le).trans_eq hsum_val
    have hNq : (N : ℝ) * q ≤ (N : ℝ) * (2 * s / (N : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left (by rwa [hq_eq]) hNpos.le
    exact hv_Nq.trans (hNq.trans_eq (by rw [Real.rpow_sub hNpos, Real.rpow_one]; ring))
  let a : ℝ := (3 * ε / 4) * (N : ℝ) ^ (1 - δ)
  have ha_pos : 0 < a := by have := Real.rpow_pos_of_pos hNpos (1 - δ); positivity
  have hset_eq :
      {ω : ℕ → UnitAddCircle |
        (3 * ε / 4) * (N : ℝ) ^ (1 - δ) ≤
          |((@Finset.filter ℕ
              (fun n ↦ interleavedSeq γ ω n ∈ gridInterval (gridMesh s ε δ N) p.1 p.2)
              (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) -
            (N : ℝ) * volume.real (gridInterval (gridMesh s ε δ N) p.1 p.2)|} =
        {ω : ℕ → UnitAddCircle | a ≤ |∑ j ∈ idx, T j ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    change a ≤ |((@Finset.filter ℕ (fun n ↦ interleavedSeq γ ω n ∈ I) (Classical.decPred _)
        (Finset.Icc 1 N)).card : ℝ) - (N : ℝ) * q| ↔ a ≤ |∑ j ∈ idx, T j ω|
    rw [interleaved_discrepancy_eq_sum]
  change P.real _ ≤ _
  rw [hset_eq]
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
  · have h1 := h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (s := idx) (fun j _ ↦ hT_memLp j) hv0.symm ha_pos
    have hneg_indep : iIndepFun (fun j ω ↦ -T j ω) P :=
      h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have h2 := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (s := idx) (fun j _ ↦ (hT_memLp j).neg) (by simpa only [neg_sq] using hv0.symm) ha_pos
    have hsub : {ω : ℕ → UnitAddCircle | a ≤ |∑ j ∈ idx, T j ω|} ⊆
        {ω | a ≤ ∑ j ∈ idx, T j ω} ∪ {ω | a ≤ ∑ j ∈ idx, -T j ω} := by
      intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib] at hω ⊢
      rcases le_abs'.mp hω with hle | hle
      · exact Or.inr (by linarith)
      · exact Or.inl hle
    calc P.real {ω | a ≤ |∑ j ∈ idx, T j ω|}
      _ ≤ P.real ({ω | a ≤ ∑ j ∈ idx, T j ω} ∪ {ω | a ≤ ∑ j ∈ idx, -T j ω}) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | a ≤ ∑ j ∈ idx, T j ω} + P.real {ω | a ≤ ∑ j ∈ idx, -T j ω} :=
          measureReal_union_le _ _
      _ = 0 := by rw [h1, h2, add_zero]
      _ ≤ _ := by positivity
  · have hbennett := h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      (s := idx) (b := 2) (ε := a) (fun j _ ↦ (hT_meas j).aemeasurable)
      (fun j _ ↦ hT_mean j) (fun j _ ↦ ae_of_all _ (hT_bd j)) (by norm_num) hv_pos ha_pos.le
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein (b := 2) (v := v) (ε := a)
      (by norm_num) hv_pos ha_pos.le
    have hNδ1_pos : 0 < (N : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos hNpos (1 - δ)
    have hden_le : 2 * (v + 2 * a / 3) ≤ 6 * s * (N : ℝ) ^ (1 - δ) := by
      have ha_rew : 2 * a / 3 = (ε / 2) * (N : ℝ) ^ (1 - δ) := by dsimp only [a]; ring
      have hεs : (ε / 2) * (N : ℝ) ^ (1 - δ) ≤ s * (N : ℝ) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_right (by linarith) hNδ1_pos.le
      linarith
    have hrate_le :
        ((3 * ε / 4) ^ 2 / (6 * s)) * (N : ℝ) ^ (1 - δ) ≤ a ^ 2 / (2 * (v + 2 * a / 3)) := by
      rw [show ((3 * ε / 4) ^ 2 / (6 * s)) * (N : ℝ) ^ (1 - δ) =
          a ^ 2 / (6 * s * (N : ℝ) ^ (1 - δ)) by dsimp only [a]; field_simp [hs.ne', hNδ1_pos.ne']]
      exact div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) hden_le
    have hexp_le : Real.exp (-a ^ 2 / (2 * (v + 2 * a / 3))) ≤
        Real.exp (-((3 * ε / 4) ^ 2 / (6 * s)) * (N : ℝ) ^ (1 - δ)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_mul]; exact neg_le_neg hrate_le
    exact hbennett.trans (mul_le_mul_of_nonneg_left (hbern.trans hexp_le) (by norm_num))

private lemma summable_rpow_mul_exp_neg_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (β : ℝ) :
    Summable fun N : ℕ ↦ (N : ℝ) ^ β * Real.exp (-c * (N : ℝ) ^ α) := by
  let b : ℝ := -(β + 2) / α
  have ho_nat := (isLittleO_exp_neg_mul_rpow_atTop hc b).comp_tendsto
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  have hO_mul := (Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ) ^ β) atTop).mul ho_nat.isBigO
  have hev_eq :
      (fun N : ℕ ↦ (N : ℝ) ^ β * ((N : ℝ) ^ α) ^ b) =ᶠ[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos,
      show β + α * b = -2 by dsimp only [b]; field_simp [hα.ne']; ring]
  exact summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num))
    (hO_mul.trans hev_eq.isBigO)

/-- **Lemma 2.2** (`\label{discrepancy}`): for i.i.d. uniform random variables $(y_n)$ on
$\mathbb{T} = \mathrm{UnitAddCircle}$, fixed $\gamma \neq 0$, $\delta \in (0, 1)$, $s > 0$, and
$\varepsilon \in (0, 2s)$, almost surely for all sufficiently large $N$ and every
$p \in \mathrm{gridPairs}(s, \varepsilon, \delta, N)$, the count discrepancy of
`interleavedSeq γ ω` on `gridInterval (gridMesh s ε δ N) p.1 p.2` is less than
$(3\varepsilon / 4) N^{1 - \delta}$. -/
theorem ae_grid_discrepancy {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {δ s ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 0 < s) (hε0 : 0 < ε) (hε2 : ε < 2 * s) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)),
      ∀ᶠ N : ℕ in atTop, ∀ p ∈ gridPairs s ε δ N,
        |((@Finset.filter ℕ
            (fun n ↦ interleavedSeq γ ω n ∈ gridInterval (gridMesh s ε δ N) p.1 p.2)
            (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) -
          (N : ℝ) * volume.real (gridInterval (gridMesh s ε δ N) p.1 p.2)| <
            (3 * ε / 4) * (N : ℝ) ^ (1 - δ) := by
  classical
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let P : Measure (ℕ → UnitAddCircle) :=
    Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)
  let c : ℝ := (3 * ε / 4) ^ 2 / (6 * s)
  have hc_pos : 0 < c := by positivity
  let bad : (ℕ × ℕ) → ℕ → Set (ℕ → UnitAddCircle) := fun p N ↦
    {ω : ℕ → UnitAddCircle |
      (3 * ε / 4) * (N : ℝ) ^ (1 - δ) ≤
        |((@Finset.filter ℕ
            (fun n ↦ interleavedSeq γ ω n ∈ gridInterval (gridMesh s ε δ N) p.1 p.2)
            (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ) -
          (N : ℝ) * volume.real (gridInterval (gridMesh s ε δ N) p.1 p.2)|}
  let E : ℕ → Set (ℕ → UnitAddCircle) := fun N ↦ ⋃ p ∈ gridPairs s ε δ N, bad p N
  have htend_zero : Tendsto (fun N : ℕ ↦ 2 * s / (N : ℝ) ^ δ) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop)
  have hev_small : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 2 * s / (N : ℝ) ^ δ < ‖γ‖ :=
    (eventually_ge_atTop 1).and (htend_zero.eventually_lt_const (norm_pos_iff.mpr hγ))
  let C : ℝ := 2 * ((8 / ε + 1) * (2 * s * (8 / ε + 1) + 1))
  have hev_bound : ∀ᶠ N : ℕ in atTop,
      P.real (E N) ≤ C * ((N : ℝ) ^ δ * Real.exp (-c * (N : ℝ) ^ (1 - δ))) := by
    filter_upwards [hev_small] with N ⟨hN, hsmall⟩
    calc P.real (E N)
      _ ≤ ∑ p ∈ gridPairs s ε δ N, P.real (bad p N) :=
          measureReal_biUnion_finset_le (gridPairs s ε δ N) _
      _ ≤ ∑ _p ∈ gridPairs s ε δ N, 2 * Real.exp (-c * (N : ℝ) ^ (1 - δ)) :=
          Finset.sum_le_sum fun p hp ↦ pair_tail_bound hs hε0 hε2 hN hsmall hp
      _ = ((gridPairs s ε δ N).card : ℝ) * (2 * Real.exp (-c * (N : ℝ) ^ (1 - δ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((8 / ε + 1) * (2 * s * (8 / ε + 1) + 1) * (N : ℝ) ^ δ) *
            (2 * Real.exp (-c * (N : ℝ) ^ (1 - δ))) :=
          mul_le_mul_of_nonneg_right (card_gridPairs_le (δ := δ) hs hε0 hδ0.le hN) (by positivity)
      _ = C * ((N : ℝ) ^ δ * Real.exp (-c * (N : ℝ) ^ (1 - δ))) := by dsimp only [C]; ring
  have hO : (fun N : ℕ ↦ P.real (E N)) =O[atTop]
      fun N : ℕ ↦ C * ((N : ℝ) ^ δ * Real.exp (-c * (N : ℝ) ^ (1 - δ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hev_bound] with N hN
    have hnn : 0 ≤ C * ((N : ℝ) ^ δ * Real.exp (-c * (N : ℝ) ^ (1 - δ))) := by positivity
    rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg hnn]
    exact hN
  have hsum_E : Summable fun N : ℕ ↦ P.real (E N) := summable_of_isBigO_nat
    ((summable_rpow_mul_exp_neg_rpow hc_pos (sub_pos.mpr hδ1) δ).mul_left C) hO
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
    rw [ae_iff]; simpa [not_not] using measure_limsup_eq_zero_of_summable_measureReal hsum_E
  filter_upwards [hae] with ω hω
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
  filter_upwards [hω] with N hNE
  intro p hp
  by_contra hnot
  exact hNE (Set.mem_biUnion hp (not_lt.mp hnot))

end Papers.arxiv_2607_10773
