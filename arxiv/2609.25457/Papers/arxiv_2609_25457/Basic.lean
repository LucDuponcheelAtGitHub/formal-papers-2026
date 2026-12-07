module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Power-Free Lattice Points and Symmetric-Box Lattice Density

Formalizes $r$-free and non-$r$-free lattice points ($\mathcal{V}_{d,r}$ and $\mathcal{W}_{d,r}$),
symmetric boxes $[-X, X]^d \cap \mathbb{Z}^d$, and symmetric-box lattice density $\mathrm{dens}(A)$
from Section 1 of Francesco Cellarosi, *Density of large holes among power-free lattice points*
(`arXiv:2609.25457v2`, `power_free_lattice_holes_v56.tex`),
under standard Lean axioms.

## Main declarations

- **Power-free points**: `nonRFreeSet`, `rFreeSet`, `mem_nonRFreeSet_iff`, `mem_rFreeSet_iff`,
  `mem_rFreeSet_iff_gcd`, `mem_rFreeSet_one_iff`, `one_mem_rFreeSet`, `rFreeSet_nonempty`,
  `zero_mem_nonRFreeSet`.
- **Boxes & density**: `boxFinset`, `boxSet`, `mem_boxFinset_iff`, `card_boxFinset`,
  `HasLatDensity`, `latDensity`, `HasLatDensity.latDensity_eq`, `HasLatDensity.unique`,
  `HasLatDensity.nonneg`, `HasLatDensity.le_one`, `HasLatDensity.mono`, `HasLatDensity.translate`,
  `HasLatDensity.preimage_add`, `HasLatDensity.union_disjoint`, `HasLatDensity.sdiff`,
  `HasLatDensity.compl`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{def:rfree}`: `nonRFreeSet`, `rFreeSet`,
  `mem_rFreeSet_iff_gcd`, `mem_rFreeSet_one_iff`, `one_mem_rFreeSet`, `zero_mem_nonRFreeSet`.
- `\label{eq:density-convention}`: `boxFinset`, `boxSet`, `HasLatDensity`, `latDensity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25457

open Filter Finset
open scoped Topology

/-! ### Power-free and non-power-free lattice points -/

section RFree

/-- The set $\mathcal{W}_{d,r} = \bigcup_p (p^r \mathbb{Z})^d$ of non-$r$-free lattice points in
$\mathbb{Z}^d$. -/
def nonRFreeSet (d r : ℕ) : Set (Fin d → ℤ) :=
  {x | ∃ p : ℕ, p.Prime ∧ ∀ i : Fin d, (p : ℤ) ^ r ∣ x i}

/-- The set $\mathcal{V}_{d,r} = \mathbb{Z}^d \setminus \mathcal{W}_{d,r}$ of $r$-free lattice
points in $\mathbb{Z}^d$. -/
def rFreeSet (d r : ℕ) : Set (Fin d → ℤ) := (nonRFreeSet d r)ᶜ

theorem nonRFreeSet_def (d r : ℕ) :
    nonRFreeSet d r = {x | ∃ p : ℕ, p.Prime ∧ ∀ i : Fin d, (p : ℤ) ^ r ∣ x i} := rfl

theorem rFreeSet_def (d r : ℕ) : rFreeSet d r = (nonRFreeSet d r)ᶜ := rfl

@[simp, grind =] theorem mem_nonRFreeSet_iff {d r : ℕ} {x : Fin d → ℤ} :
    x ∈ nonRFreeSet d r ↔ ∃ p : ℕ, p.Prime ∧ ∀ i : Fin d, (p : ℤ) ^ r ∣ x i := Iff.rfl

@[simp, grind =] theorem mem_rFreeSet_iff {d r : ℕ} {x : Fin d → ℤ} :
    x ∈ rFreeSet d r ↔ ∀ p : ℕ, p.Prime → ∃ i : Fin d, ¬ (p : ℤ) ^ r ∣ x i := by simp [rFreeSet]

theorem mem_rFreeSet_iff_notMem {d r : ℕ} {x : Fin d → ℤ} :
    x ∈ rFreeSet d r ↔ x ∉ nonRFreeSet d r := Iff.rfl

theorem notMem_rFreeSet_iff {d r : ℕ} {x : Fin d → ℤ} :
    x ∉ rFreeSet d r ↔ x ∈ nonRFreeSet d r := not_not

theorem compl_nonRFreeSet (d r : ℕ) : (nonRFreeSet d r)ᶜ = rFreeSet d r := rfl
theorem compl_rFreeSet (d r : ℕ) : (rFreeSet d r)ᶜ = nonRFreeSet d r := compl_compl _
theorem disjoint_rFreeSet_nonRFreeSet (d r : ℕ) :
    Disjoint (rFreeSet d r) (nonRFreeSet d r) := disjoint_compl_left

/-- A lattice point $x \in \mathbb{Z}^d$ is $r$-free iff no $p^r$ divides
$\gcd(|x_1|, \ldots, |x_d|)$. -/
theorem mem_rFreeSet_iff_gcd {d r : ℕ} {x : Fin d → ℤ} :
    x ∈ rFreeSet d r ↔ ∀ p : ℕ, p.Prime → ¬ p ^ r ∣ Finset.univ.gcd (fun i ↦ (x i).natAbs) := by
  rw [mem_rFreeSet_iff_notMem, mem_nonRFreeSet_iff, not_exists]
  refine forall_congr' fun p ↦ ?_
  rw [not_and]
  refine imp_congr_right fun _ ↦ ?_
  rw [Finset.dvd_gcd_iff]
  refine not_congr (forall_congr' fun i ↦ ?_)
  rw [← Nat.cast_pow, Int.natCast_dvd]
  simp

/-- A lattice point $x \in \mathbb{Z}^d$ is $1$-free iff $\gcd(|x_1|, \ldots, |x_d|) = 1$. -/
theorem mem_rFreeSet_one_iff {d : ℕ} {x : Fin d → ℤ} :
    x ∈ rFreeSet d 1 ↔ Finset.univ.gcd (fun i ↦ (x i).natAbs) = 1 := by
  rw [mem_rFreeSet_iff_gcd]
  set g := Finset.univ.gcd (fun i : Fin d ↦ (x i).natAbs)
  refine ⟨fun hg ↦ by_contra fun hne ↦ ?_,
    fun hg p hp hdiv ↦ hp.not_dvd_one (by simpa [hg] using hdiv)⟩
  rcases eq_or_ne g 0 with hg0 | hg0
  · exact hg 2 Nat.prime_two (hg0 ▸ dvd_zero _)
  · have hg1 : 1 < g := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hg0, hne⟩
    exact hg g.minFac (Nat.minFac_prime hg1.ne') (by simpa using Nat.minFac_dvd g)

/-- For $d \ge 1$ and $r \ge 1$, the all-ones vector lies in $\mathcal{V}_{d,r}$. -/
theorem one_mem_rFreeSet {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    (1 : Fin d → ℤ) ∈ rFreeSet d r := by
  rw [mem_rFreeSet_iff]
  refine fun p hp ↦ ⟨⟨0, hd⟩, ?_⟩
  rw [Pi.one_apply, ← Nat.cast_pow, Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (one_lt_pow₀ hp.one_lt (by omega))

/-- For $d \ge 1$ and $r \ge 1$, $\mathcal{V}_{d,r}$ is nonempty. -/
theorem rFreeSet_nonempty {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) : (rFreeSet d r).Nonempty :=
  ⟨1, one_mem_rFreeSet hd hr⟩

/-- The origin $0 \in \mathbb{Z}^d$ is non-$r$-free for all $d, r \in \mathbb{N}$. -/
theorem zero_mem_nonRFreeSet (d r : ℕ) : (0 : Fin d → ℤ) ∈ nonRFreeSet d r :=
  ⟨2, Nat.prime_two, fun _ ↦ dvd_zero _⟩

end RFree

/-! ### Centered boxes and symmetric-box lattice density -/

section Density

/-- The finite symmetric box $[-X, X]^d \cap \mathbb{Z}^d$ as a `Finset`. -/
def boxFinset (d X : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(X : ℤ)) (X : ℤ))

/-- The symmetric box $[-X, X]^d \cap \mathbb{Z}^d$ as a `Set`. -/
def boxSet (d X : ℕ) : Set (Fin d → ℤ) := (boxFinset d X : Set (Fin d → ℤ))

theorem boxFinset_def (d X : ℕ) :
    boxFinset d X = Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(X : ℤ)) (X : ℤ)) := rfl

theorem boxSet_def (d X : ℕ) : boxSet d X = (boxFinset d X : Set (Fin d → ℤ)) := rfl

@[simp, grind =]
theorem mem_boxFinset_iff {d X : ℕ} {x : Fin d → ℤ} :
    x ∈ boxFinset d X ↔ ∀ i : Fin d, -(X : ℤ) ≤ x i ∧ x i ≤ X := by simp [boxFinset]

@[simp, grind =]
theorem mem_boxSet_iff {d X : ℕ} {x : Fin d → ℤ} :
    x ∈ boxSet d X ↔ ∀ i : Fin d, -(X : ℤ) ≤ x i ∧ x i ≤ X := by simp [boxSet]

theorem mem_boxFinset_iff_natAbs {d X : ℕ} {x : Fin d → ℤ} :
    x ∈ boxFinset d X ↔ ∀ i : Fin d, (x i).natAbs ≤ X := by
  rw [mem_boxFinset_iff]; exact forall_congr' fun _ ↦ by omega

@[simp]
theorem card_boxFinset (d X : ℕ) : (boxFinset d X).card = (2 * X + 1) ^ d := by
  rw [boxFinset, Fintype.card_piFinset, prod_const, card_fin, Int.card_Icc]
  rw [show ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 by omega]

theorem zero_mem_boxFinset (d X : ℕ) : (0 : Fin d → ℤ) ∈ boxFinset d X := by
  simp only [mem_boxFinset_iff, Pi.zero_apply]; intro _; omega

theorem boxFinset_mono {d X Y : ℕ} (h : X ≤ Y) : boxFinset d X ⊆ boxFinset d Y := by
  intro x hx; rw [mem_boxFinset_iff] at hx ⊢; exact fun i ↦ by have := hx i; omega

theorem boxSet_mono {d X Y : ℕ} (h : X ≤ Y) : boxSet d X ⊆ boxSet d Y := boxFinset_mono h

/-- `HasLatDensity d A L` holds when the symmetric-box density of $A \subseteq \mathbb{Z}^d$
exists and equals $L$. -/
def HasLatDensity (d : ℕ) (A : Set (Fin d → ℤ)) (L : ℝ) : Prop :=
  Tendsto (fun X : ℕ ↦ ((A ∩ boxSet d X).ncard : ℝ) / ((2 * (X : ℝ) + 1) ^ d)) atTop (𝓝 L)

/-- The symmetric-box lattice density $\mathrm{dens}(A)$ of $A \subseteq \mathbb{Z}^d$
(defaulting to `0` via `Filter.limUnder` if the limit does not exist). -/
noncomputable def latDensity (d : ℕ) (A : Set (Fin d → ℤ)) : ℝ :=
  limUnder atTop (fun X : ℕ ↦ ((A ∩ boxSet d X).ncard : ℝ) / ((2 * (X : ℝ) + 1) ^ d))

theorem hasLatDensity_def (d : ℕ) (A : Set (Fin d → ℤ)) (L : ℝ) :
    HasLatDensity d A L ↔
      Tendsto (fun X : ℕ ↦ ((A ∩ boxSet d X).ncard : ℝ) / ((2 * (X : ℝ) + 1) ^ d))
        atTop (𝓝 L) := Iff.rfl

theorem latDensity_def (d : ℕ) (A : Set (Fin d → ℤ)) :
    latDensity d A =
      limUnder atTop (fun X : ℕ ↦ ((A ∩ boxSet d X).ncard : ℝ) / ((2 * (X : ℝ) + 1) ^ d)) := rfl

private lemma box_denom_pos (d X : ℕ) : (0 : ℝ) < (2 * (X : ℝ) + 1) ^ d := by positivity

private lemma boxSet_finite (d X : ℕ) : (boxSet d X).Finite := (boxFinset d X).finite_toSet

private lemma boxSet_ncard (d X : ℕ) : ((boxSet d X).ncard : ℝ) = (2 * (X : ℝ) + 1) ^ d := by
  rw [boxSet, Set.ncard_coe_finset, card_boxFinset]; push_cast; ring

/-- If `HasLatDensity d A L`, then `latDensity d A = L`. -/
theorem HasLatDensity.latDensity_eq {d : ℕ} {A : Set (Fin d → ℤ)} {L : ℝ}
    (h : HasLatDensity d A L) : latDensity d A = L := h.limUnder_eq

/-- Symmetric-box lattice density limits are unique. -/
theorem HasLatDensity.unique {d : ℕ} {A : Set (Fin d → ℤ)} {L₁ L₂ : ℝ}
    (h₁ : HasLatDensity d A L₁) (h₂ : HasLatDensity d A L₂) : L₁ = L₂ := tendsto_nhds_unique h₁ h₂

/-- Lattice density is nonnegative. -/
theorem HasLatDensity.nonneg {d : ℕ} {A : Set (Fin d → ℤ)} {L : ℝ}
    (h : HasLatDensity d A L) : 0 ≤ L :=
  ge_of_tendsto h (Eventually.of_forall fun _ ↦ by positivity)

/-- Lattice density is at most `1`. -/
theorem HasLatDensity.le_one {d : ℕ} {A : Set (Fin d → ℤ)} {L : ℝ}
    (h : HasLatDensity d A L) : L ≤ 1 := by
  refine le_of_tendsto h (Eventually.of_forall fun X ↦ (div_le_one (box_denom_pos d X)).mpr ?_)
  have hle := Set.ncard_le_ncard (Set.inter_subset_right (s := A) (t := boxSet d X))
    (boxSet_finite d X)
  exact (Nat.cast_le.mpr hle).trans_eq (boxSet_ncard d X)

/-- Monotonicity of lattice density with respect to set inclusion. -/
theorem HasLatDensity.mono {d : ℕ} {A B : Set (Fin d → ℤ)} {L₁ L₂ : ℝ}
    (hAB : A ⊆ B) (hA : HasLatDensity d A L₁) (hB : HasLatDensity d B L₂) : L₁ ≤ L₂ := by
  refine le_of_tendsto_of_tendsto hA hB (Eventually.of_forall fun X ↦ ?_)
  have hle := Set.ncard_le_ncard (Set.inter_subset_inter_left (boxSet d X) hAB)
    ((boxSet_finite d X).subset Set.inter_subset_right)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (box_denom_pos d X).le

theorem HasLatDensity.mono_latDensity {d : ℕ} {A B : Set (Fin d → ℤ)}
    (hAB : A ⊆ B) (hA : ∃ L₁, HasLatDensity d A L₁) (hB : ∃ L₂, HasLatDensity d B L₂) :
    latDensity d A ≤ latDensity d B := by
  obtain ⟨L₁, h₁⟩ := hA; obtain ⟨L₂, h₂⟩ := hB
  rw [h₁.latDensity_eq, h₂.latDensity_eq]; exact HasLatDensity.mono hAB h₁ h₂

private lemma tendsto_box_ratio_add (d M : ℕ) :
    Tendsto (fun X : ℕ ↦ (2 * ((X + M : ℕ) : ℝ) + 1) ^ d / (2 * (X : ℝ) + 1) ^ d)
      atTop (𝓝 1) := by
  have hbase : Tendsto (fun X : ℕ ↦ (2 * ((X + M : ℕ) : ℝ) + 1) / (2 * (X : ℝ) + 1))
      atTop (𝓝 1) := by
    have hsplit : ∀ X : ℕ, (2 * ((X + M : ℕ) : ℝ) + 1) / (2 * (X : ℝ) + 1) =
        1 + (2 * (M : ℝ)) / (2 * (X : ℝ) + 1) := fun X ↦ by
      have : (2 * (X : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp; ring
    simp_rw [hsplit]
    have hlim : Tendsto (fun X : ℕ ↦ (2 * (M : ℝ)) / (2 * (X : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add hlim
  simpa [div_pow, one_pow] using hbase.pow d

private lemma tendsto_box_ratio_sub (d M : ℕ) :
    Tendsto (fun X : ℕ ↦ (2 * ((X - M : ℕ) : ℝ) + 1) ^ d / (2 * (X : ℝ) + 1) ^ d)
      atTop (𝓝 1) := by
  have hshift := ((tendsto_box_ratio_add d M).inv₀ one_ne_zero).comp (tendsto_sub_atTop_nat M)
  rw [inv_one] at hshift
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop M] with X hMX
  have hsub : ((X - M : ℕ) : ℝ) + (M : ℝ) = (X : ℝ) := by exact_mod_cast Nat.sub_add_cancel hMX
  simp only [Function.comp_apply, inv_div, Nat.cast_add, hsub]

/-- Lattice density is invariant under lattice translations. -/
theorem HasLatDensity.translate {d : ℕ} {A : Set (Fin d → ℤ)} {L : ℝ}
    (h : HasLatDensity d A L) (t : Fin d → ℤ) :
    HasLatDensity d ((fun x ↦ t + x) '' A) L := by
  let M : ℕ := Finset.univ.sup (fun i : Fin d ↦ (t i).natAbs)
  have ht_le : ∀ i : Fin d, (t i).natAbs ≤ M :=
    fun i ↦ Finset.le_sup (f := fun i ↦ (t i).natAbs) (mem_univ i)
  let T : Set (Fin d → ℤ) := (fun x ↦ t + x) '' A
  have hup_n : ∀ X : ℕ, (T ∩ boxSet d X).ncard ≤ (A ∩ boxSet d (X + M)).ncard := by
    intro X
    rw [← Set.ncard_image_of_injective (A ∩ boxSet d (X + M)) (add_right_injective t)]
    refine Set.ncard_le_ncard ?_
      (((boxSet_finite d (X + M)).subset Set.inter_subset_right).image _)
    rintro y ⟨⟨x, hxA, rfl⟩, hyB⟩; refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
    rw [mem_boxSet_iff] at hyB ⊢
    intro i; have hi := hyB i; have hti := ht_le i; simp only [Pi.add_apply] at hi; omega
  have hlo_n : ∀ X : ℕ, M ≤ X → (A ∩ boxSet d (X - M)).ncard ≤ (T ∩ boxSet d X).ncard := by
    intro X hMX
    rw [← Set.ncard_image_of_injective (A ∩ boxSet d (X - M)) (add_right_injective t)]
    refine Set.ncard_le_ncard ?_ ((boxSet_finite d X).subset Set.inter_subset_right)
    rintro y ⟨x, ⟨hxA, hxB⟩, rfl⟩; refine ⟨⟨x, hxA, rfl⟩, ?_⟩
    rw [mem_boxSet_iff] at hxB ⊢
    intro i; have hi := hxB i; have hti := ht_le i; simp only [Pi.add_apply]; omega
  have hup : Tendsto (fun X : ℕ ↦ ((A ∩ boxSet d (X + M)).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d)
      atTop (𝓝 L) := by
    have hm := (h.comp (tendsto_add_atTop_nat M)).mul (tendsto_box_ratio_add d M)
    rw [mul_one] at hm
    refine hm.congr fun X ↦ ?_
    dsimp only [Function.comp_apply]
    have hne : (2 * ((X + M : ℕ) : ℝ) + 1) ^ d ≠ 0 := (box_denom_pos d (X + M)).ne'
    field_simp
  have hlo : Tendsto (fun X : ℕ ↦ ((A ∩ boxSet d (X - M)).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d)
      atTop (𝓝 L) := by
    have hm := (h.comp (tendsto_sub_atTop_nat M)).mul (tendsto_box_ratio_sub d M)
    rw [mul_one] at hm
    refine hm.congr fun X ↦ ?_
    dsimp only [Function.comp_apply]
    have hne : (2 * ((X - M : ℕ) : ℝ) + 1) ^ d ≠ 0 := (box_denom_pos d (X - M)).ne'
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_ge_atTop M] with X hMX
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hlo_n X hMX)) (box_denom_pos d X).le
  · exact Eventually.of_forall fun X ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hup_n X)) (box_denom_pos d X).le

theorem HasLatDensity.preimage_add {d : ℕ} {A : Set (Fin d → ℤ)} {L : ℝ}
    (h : HasLatDensity d A L) (t : Fin d → ℤ) : HasLatDensity d {x | x + t ∈ A} L := by
  have heq : {x : Fin d → ℤ | x + t ∈ A} = (fun x ↦ (-t) + x) '' A := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x + t, hx, by ext i; simp [add_comm]⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa [add_comm, add_left_comm, add_assoc] using hy⟩
  rw [heq]; exact h.translate (-t)

/-- Finite additivity of lattice density on disjoint sets. -/
theorem HasLatDensity.union_disjoint {d : ℕ} {A B : Set (Fin d → ℤ)} {L₁ L₂ : ℝ}
    (hdisj : Disjoint A B) (hA : HasLatDensity d A L₁) (hB : HasLatDensity d B L₂) :
    HasLatDensity d (A ∪ B) (L₁ + L₂) := by
  have hadd : (fun X : ℕ ↦ (((A ∪ B) ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d) =
      fun X : ℕ ↦ ((A ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d +
        ((B ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d := by
    ext X
    rw [Set.union_inter_distrib_right, Set.ncard_union_eq
      (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
      ((boxSet_finite d X).subset Set.inter_subset_right)
      ((boxSet_finite d X).subset Set.inter_subset_right)]
    push_cast; ring
  rw [hasLatDensity_def, hadd]; exact hA.add hB

/-- Difference rule for lattice density when `B ⊆ A`. -/
theorem HasLatDensity.sdiff {d : ℕ} {A B : Set (Fin d → ℤ)} {L₁ L₂ : ℝ}
    (hBA : B ⊆ A) (hA : HasLatDensity d A L₁) (hB : HasLatDensity d B L₂) :
    HasLatDensity d (A \ B) (L₁ - L₂) := by
  have hsub : (fun X : ℕ ↦ (((A \ B) ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d) =
      fun X : ℕ ↦ ((A ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d -
        ((B ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d := by
    ext X
    have hsplit : ((A \ B) ∩ boxSet d X).ncard + (B ∩ boxSet d X).ncard =
        (A ∩ boxSet d X).ncard := by
      have hdj : Disjoint ((A \ B) ∩ boxSet d X) (B ∩ boxSet d X) :=
        disjoint_sdiff_self_left.mono Set.inter_subset_left Set.inter_subset_left
      rw [← Set.ncard_union_eq hdj
        ((boxSet_finite d X).subset Set.inter_subset_right)
        ((boxSet_finite d X).subset Set.inter_subset_right),
        ← Set.union_inter_distrib_right, Set.sdiff_union_of_subset hBA]
    have hsplitR : (((A \ B) ∩ boxSet d X).ncard : ℝ) + ((B ∩ boxSet d X).ncard : ℝ) =
        ((A ∩ boxSet d X).ncard : ℝ) := by exact_mod_cast hsplit
    rw [eq_sub_of_add_eq hsplitR]; ring
  rw [hasLatDensity_def, hsub]; exact hA.sub hB

/-- Complement rule for lattice density. -/
theorem HasLatDensity.compl {d : ℕ} {A : Set (Fin d → ℤ)} {L : ℝ}
    (h : HasLatDensity d A L) : HasLatDensity d Aᶜ (1 - L) := by
  have heq : (fun X : ℕ ↦ ((Aᶜ ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d) =
      fun X : ℕ ↦ 1 - ((A ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d := by
    ext X
    have hsplit : (Aᶜ ∩ boxSet d X).ncard + (A ∩ boxSet d X).ncard = (boxSet d X).ncard := by
      have hdj : Disjoint (Aᶜ ∩ boxSet d X) (A ∩ boxSet d X) :=
        disjoint_compl_left.mono Set.inter_subset_left Set.inter_subset_left
      rw [← Set.ncard_union_eq hdj
        ((boxSet_finite d X).subset Set.inter_subset_right)
        ((boxSet_finite d X).subset Set.inter_subset_right),
        ← Set.union_inter_distrib_right, Set.compl_union_self, Set.univ_inter]
    have hsplitR : ((Aᶜ ∩ boxSet d X).ncard : ℝ) + ((A ∩ boxSet d X).ncard : ℝ) =
        (2 * (X : ℝ) + 1) ^ d := by rw [← boxSet_ncard d X]; exact_mod_cast hsplit
    rw [eq_sub_of_add_eq hsplitR, sub_div, div_self (box_denom_pos d X).ne']
  rw [hasLatDensity_def, heq]; exact tendsto_const_nhds.sub h

theorem hasLatDensity_univ (d : ℕ) : HasLatDensity d Set.univ 1 := by
  refine tendsto_const_nhds.congr fun X ↦ ?_
  rw [Set.univ_inter, boxSet_ncard, div_self (box_denom_pos d X).ne']

theorem hasLatDensity_empty (d : ℕ) : HasLatDensity d ∅ 0 := by
  simpa using (hasLatDensity_univ d).compl

end Density

end Papers.arxiv_2609_25457
