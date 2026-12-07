module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Xu, "Affine Subspace Statistics in
   the Hypercube", arXiv:2604.13402 (v1), https://arxiv.org/abs/2604.13402v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13402.Defs

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Averaging Identities and Flat-vs-Subcube Comparison in the Hypercube

This module establishes the averaging identities over intermediate $m$-dimensional affine flats and
axis-aligned $m$-subcubes, the antitonicity and convergence of the extremal statistics
$\lambda^*(n, d, s)$ and $\lambda(n, d, s)$, and the fundamental comparison inequality
$\lambda^*(d, s) \le \lambda(d, s)$.

## Main declarations

- `card_affFinset_le_filter_ge`, `exists_affineMap_affFinset`, `card_affFinset_filter_le_flat`,
  `localFlatStat_eq_flatStat`, `flatStat_eq_avg_localFlatStat`, `maxFlatStat_antitone`,
  `tendsto_maxFlatStat`, `flatLimit_le_maxFlatStat`: averaging over intermediate $m$-flats,
  antitonicity of $\lambda^*(n, d, s)$ in $n$, and convergence to $\lambda^*(d, s)$.
- `card_subcubeFinset_le_filter_ge`, `card_subcubeFinset_filter_le`,
  `localSubcubeStat_eq_subcubeStat`, `subcubeStat_eq_avg_localSubcubeStat`,
  `maxSubcubeStat_antitone`, `tendsto_maxSubcubeStat`, `subcubeLimit_le_maxSubcubeStat`:
  averaging over intermediate $m$-subcubes, antitonicity of $\lambda(n, d, s)$ in $n$, and
  convergence to $\lambda(d, s)$.
- `exists_affineEquiv_map_eq`, `flatStat_le_maxSubcubeStat`, `maxFlatStat_le_maxSubcubeStat`,
  `flatLimit_le_subcubeLimit`: transitivity of the affine group on $d$-flats and the fundamental
  comparison inequality $\lambda^*(d, s) \le \lambda(d, s)$.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Introduction: monotonicity of $\lambda(n, d, s)$ and $\lambda^*(n, d, s)$ in $n$, existence of
    the limits $\lambda(d, s)$ and $\lambda^*(d, s)$, and the comparison
    $\lambda^*(d, s) \le \lambda(d, s)$.
  - Section on even $s$: averaging identity
    $\lambda^*(n, d, s, A) = \mathbb{E}_{F \sim \mathrm{Aff}(n, m)}[\lambda_F]$ and local flat
    reduction to $\mathbb{F}_2^m$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_13402

open Filter
open scoped Topology

section FlatAveraging

/-- The number of $m$-flats in `affFinset n m` containing a given $d$-flat `Q ∈ affFinset n d`
(with `d ≤ m`) is `qBinom 2 (n - d) (m - d)`. -/
theorem card_affFinset_le_filter_ge {n m d : ℕ} (hdm : d ≤ m)
    {Q : AffineSubspace (ZMod 2) (F2Vec n)} (hQ : Q ∈ affFinset n d)
    [DecidablePred (Q ≤ ·)] :
    ((affFinset n m).filter (Q ≤ ·)).card = qBinom 2 (n - d) (m - d) := by
  classical
  obtain ⟨⟨p, hpQ⟩, hdimQ⟩ := mem_affFinset.mp hQ
  let S₁ := (affFinset n m).filter (Q ≤ ·)
  let S₂ := Finset.univ.filter (fun W : Submodule (ZMod 2) (F2Vec n) ↦
    Q.direction ≤ W ∧ W ≤ ⊤ ∧ Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) Q.direction +
      (m - d))
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij' (fun F _ ↦ F.direction) (fun W _ ↦ AffineSubspace.mk' p W)
      ?_ ?_ ?_ ?_
    · intro F hF
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, mem_affFinset,
        le_top] at hF ⊢
      refine ⟨AffineSubspace.direction_le hF.2, ?_⟩
      rw [hF.1.2, hdimQ]
      omega
    · intro W hW
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, mem_affFinset,
        le_top] at hW ⊢
      refine ⟨⟨AffineSubspace.mk'_nonempty p W, ?_⟩, ?_⟩
      · rw [AffineSubspace.direction_mk', hW.2, hdimQ]
        omega
      · intro x hx
        rw [AffineSubspace.mem_mk']
        exact hW.1 (AffineSubspace.vsub_mem_direction hx hpQ)
    · intro F hF
      simp only [S₁, Finset.mem_filter] at hF
      exact AffineSubspace.mk'_eq (hF.2 hpQ)
    · intro W _
      exact AffineSubspace.direction_mk' p W
  rw [hbij]
  have hcount := Submodule.card_le_and_le_and_finrank_eq (F := ZMod 2) (V := F2Vec n)
    (le_top : Q.direction ≤ ⊤) (m - d)
  rw [ZMod.card, (Submodule.topEquiv (R := ZMod 2) (M := F2Vec n)).finrank_eq,
    finrank_f2Vec, hdimQ] at hcount
  convert hcount

/-- Every $m$-flat `F ∈ affFinset n m` is the image of an injective affine map
`F2Vec m →ᵃ[ZMod 2] F2Vec n`. -/
theorem exists_affineMap_affFinset {n m : ℕ} {F : AffineSubspace (ZMod 2) (F2Vec n)}
    (hF : F ∈ affFinset n m) :
    ∃ ι : F2Vec m →ᵃ[ZMod 2] F2Vec n, Function.Injective ι ∧ Set.range ι = (F : Set (F2Vec n)) := by
  obtain ⟨⟨p, hp⟩, hdim⟩ := mem_affFinset.mp hF
  let L : F2Vec m ≃ₗ[ZMod 2] F.direction :=
    LinearEquiv.ofFinrankEq (F2Vec m) F.direction (by rw [finrank_f2Vec, hdim])
  let ι : F2Vec m →ᵃ[ZMod 2] F2Vec n :=
    { toFun := fun x ↦ (L x : F2Vec n) + p
      linear := F.direction.subtype.comp L.toLinearMap
      map_vadd' := fun x v ↦ by
        simp [vadd_eq_add, map_add, add_assoc] }
  refine ⟨ι, ?_, ?_⟩
  · intro x₁ x₂ h
    have hL : L x₁ = L x₂ := Subtype.ext (add_right_cancel h)
    exact L.injective hL
  · ext y
    simp only [Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact AffineSubspace.vadd_mem_of_mem_direction (L x).2 hp
    · intro hy
      refine ⟨L.symm ⟨y - p, AffineSubspace.vsub_mem_direction hy hp⟩, ?_⟩
      change (L (L.symm ⟨y - p, AffineSubspace.vsub_mem_direction hy hp⟩) : F2Vec n) + p = y
      simp [L]

private lemma affineMap_linear_injective {n m : ℕ} {ι : F2Vec m →ᵃ[ZMod 2] F2Vec n}
    (hι : Function.Injective ι) : Function.Injective ι.linear := by
  intro v₁ v₂ hv
  have h1 : ι v₁ = ι.linear v₁ + ι 0 := by
    simpa [vadd_eq_add] using ι.map_vadd 0 v₁
  have h2 : ι v₂ = ι.linear v₂ + ι 0 := by
    simpa [vadd_eq_add] using ι.map_vadd 0 v₂
  exact hι (by rw [h1, h2, hv])

private lemma card_filter_affFinset_le_and_eq_of_range {n m d s : ℕ}
    {F : AffineSubspace (ZMod 2) (F2Vec n)} (ι : F2Vec m →ᵃ[ZMod 2] F2Vec n)
    (hι : Function.Injective ι) (hrange : Set.range ι = (F : Set (F2Vec n)))
    (A : Finset (F2Vec n))
    [DecidablePred (· ≤ F)]
    [∀ Q : AffineSubspace (ZMod 2) (F2Vec n), DecidablePred (· ∈ Q)]
    [DecidablePred (fun Q : AffineSubspace (ZMod 2) (F2Vec n) ↦
      Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)]
    [∀ Q' : AffineSubspace (ZMod 2) (F2Vec m), DecidablePred (· ∈ Q')]
    [DecidablePred (fun Q' : AffineSubspace (ZMod 2) (F2Vec m) ↦
      ((Finset.univ.filter fun x ↦ ι x ∈ A).filter (· ∈ Q')).card = s)] :
    ((affFinset n d).filter (· ≤ F)).card = (affFinset m d).card ∧
      ((affFinset n d).filter (fun Q ↦ Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)).card =
        ((affFinset m d).filter (fun Q' ↦
          ((Finset.univ.filter fun x ↦ ι x ∈ A).filter (· ∈ Q')).card = s)).card := by
  classical
  have hlin : Function.Injective ι.linear := affineMap_linear_injective hι
  let B : Finset (F2Vec m) := Finset.univ.filter (fun x ↦ ι x ∈ A)
  have hmap_mem : ∀ Q' ∈ affFinset m d, Q'.map ι ∈ (affFinset n d).filter (· ≤ F) := by
    intro Q' hQ'
    obtain ⟨⟨x₀, hx₀⟩, hdim⟩ := mem_affFinset.mp hQ'
    rw [Finset.mem_filter, mem_affFinset]
    refine ⟨⟨⟨ι x₀, AffineSubspace.mem_map.mpr ⟨x₀, hx₀, rfl⟩⟩, ?_⟩, ?_⟩
    · rw [AffineSubspace.map_direction,
        (Submodule.equivMapOfInjective ι.linear hlin Q'.direction).symm.finrank_eq, hdim]
    · intro y hy
      obtain ⟨x, _, rfl⟩ := AffineSubspace.mem_map.mp hy
      change ι x ∈ (F : Set (F2Vec n))
      rw [← hrange]
      exact Set.mem_range_self x
  have hcomap_map : ∀ {Q : AffineSubspace (ZMod 2) (F2Vec n)}, Q ≤ F → (Q.comap ι).map ι = Q := by
    intro Q hQF
    ext y
    simp only [AffineSubspace.mem_map, AffineSubspace.mem_comap]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hyF : y ∈ Set.range ι := hrange ▸ hQF hy
      obtain ⟨x, rfl⟩ := hyF
      exact ⟨x, hy, rfl⟩
  have hcomap_mem : ∀ Q ∈ (affFinset n d).filter (· ≤ F), Q.comap ι ∈ affFinset m d := by
    intro Q hQ
    rw [Finset.mem_filter, mem_affFinset] at hQ
    obtain ⟨⟨⟨y, hyQ⟩, hdim⟩, hQF⟩ := hQ
    have hyF : y ∈ Set.range ι := hrange ▸ hQF hyQ
    obtain ⟨x, rfl⟩ := hyF
    rw [mem_affFinset]
    refine ⟨⟨x, hyQ⟩, ?_⟩
    have hdir : ((Q.comap ι).map ι).direction = Q.direction := by rw [hcomap_map hQF]
    rw [AffineSubspace.map_direction] at hdir
    have hfin := (Submodule.equivMapOfInjective ι.linear hlin (Q.comap ι).direction).finrank_eq
    rw [hfin, hdir, hdim]
  have hcard_all : ((affFinset n d).filter (· ≤ F)).card = (affFinset m d).card := by
    refine Finset.card_bij' (fun (Q : AffineSubspace (ZMod 2) (F2Vec n)) _ ↦ Q.comap ι)
      (fun (Q' : AffineSubspace (ZMod 2) (F2Vec m)) _ ↦ Q'.map ι) ?_ ?_ ?_ ?_
    · exact hcomap_mem
    · exact hmap_mem
    · intro Q hQ
      exact hcomap_map (Finset.mem_filter.mp hQ).2
    · intro Q' _
      exact AffineSubspace.comap_map_eq_of_injective hι Q'
  have hcard_inter : ∀ Q' : AffineSubspace (ZMod 2) (F2Vec m),
      (A.filter (· ∈ Q'.map ι)).card = (B.filter (· ∈ Q')).card := by
    intro Q'
    refine (Finset.card_bij (fun (x : F2Vec m) _ ↦ ι x) ?_ (fun _ _ _ _ h ↦ hι h) ?_).symm
    · intro x hx
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.mpr ⟨hx.1, AffineSubspace.mem_map.mpr ⟨x, hx.2, rfl⟩⟩
    · intro y hy
      simp only [Finset.mem_filter, AffineSubspace.mem_map] at hy
      obtain ⟨hyA, x, hxQ', rfl⟩ := hy
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hyA⟩, hxQ'⟩, rfl⟩
  refine ⟨hcard_all, ?_⟩
  refine Finset.card_bij' (fun (Q : AffineSubspace (ZMod 2) (F2Vec n)) _ ↦ Q.comap ι)
    (fun (Q' : AffineSubspace (ZMod 2) (F2Vec m)) _ ↦ Q'.map ι) ?_ ?_ ?_ ?_
  · intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    have hQ' := hcomap_mem Q (Finset.mem_filter.mpr ⟨hQ.1, hQ.2.1⟩)
    refine ⟨hQ', ?_⟩
    rw [← hcard_inter, hcomap_map hQ.2.1, hQ.2.2]
  · intro Q' hQ'
    rw [Finset.mem_filter] at hQ' ⊢
    have hQ := hmap_mem Q' hQ'.1
    rw [Finset.mem_filter] at hQ
    refine ⟨hQ.1, hQ.2, ?_⟩
    rw [hcard_inter, hQ'.2]
  · intro Q hQ
    exact hcomap_map (Finset.mem_filter.mp hQ).2.1
  · intro Q' _
    exact AffineSubspace.comap_map_eq_of_injective hι Q'

/-- The number of $d$-flats contained in an $m$-flat `F ∈ affFinset n m` equals
`(affFinset m d).card`. -/
theorem card_affFinset_filter_le_flat {n m d : ℕ} {F : AffineSubspace (ZMod 2) (F2Vec n)}
    (hF : F ∈ affFinset n m) [DecidablePred (· ≤ F)] :
    ((affFinset n d).filter (· ≤ F)).card = (affFinset m d).card := by
  classical
  obtain ⟨ι, hι, hrange⟩ := exists_affineMap_affFinset hF
  convert
    (card_filter_affFinset_le_and_eq_of_range (s := 0) ι hι hrange (∅ : Finset (F2Vec n))).1

/-- For any injective affine parameterization `ι : F2Vec m →ᵃ[ZMod 2] F2Vec n` with range `F`,
`localFlatStat n d s F A` equals `flatStat m d s (Finset.univ.filter fun x ↦ ι x ∈ A)`. -/
theorem localFlatStat_eq_flatStat_of_range {n m d s : ℕ}
    {F : AffineSubspace (ZMod 2) (F2Vec n)} (ι : F2Vec m →ᵃ[ZMod 2] F2Vec n)
    (hι : Function.Injective ι) (hrange : Set.range ι = (F : Set (F2Vec n)))
    (A : Finset (F2Vec n)) :
    localFlatStat n d s F A = flatStat m d s (Finset.univ.filter fun x ↦ ι x ∈ A) := by
  classical
  have hcards := card_filter_affFinset_le_and_eq_of_range (d := d) (s := s) ι hι hrange A
  rw [localFlatStat_eq_div, flatStat_eq_div, hcards.1, hcards.2]

/-- For every $m$-flat `F ∈ affFinset n m` and subset `A : Finset (F2Vec n)`, there exists
`B : Finset (F2Vec m)` such that `localFlatStat n d s F A = flatStat m d s B`. -/
theorem localFlatStat_eq_flatStat {n m d s : ℕ} {F : AffineSubspace (ZMod 2) (F2Vec n)}
    (hF : F ∈ affFinset n m) (A : Finset (F2Vec n)) :
    ∃ B : Finset (F2Vec m), localFlatStat n d s F A = flatStat m d s B := by
  obtain ⟨ι, hι, hrange⟩ := exists_affineMap_affFinset hF
  exact ⟨Finset.univ.filter fun x ↦ ι x ∈ A,
    localFlatStat_eq_flatStat_of_range ι hι hrange A⟩

/-- For every $m$-flat `F ∈ affFinset n m`, `localFlatStat n d s F A ≤ maxFlatStat m d s`. -/
theorem localFlatStat_le_maxFlatStat {n m d s : ℕ} {F : AffineSubspace (ZMod 2) (F2Vec n)}
    (hF : F ∈ affFinset n m) (A : Finset (F2Vec n)) :
    localFlatStat n d s F A ≤ maxFlatStat m d s := by
  obtain ⟨B, hB⟩ := localFlatStat_eq_flatStat hF A
  rw [hB]
  exact flatStat_le_maxFlatStat m d s B

/-- Averaging identity over intermediate $m$-flats (`d ≤ m ≤ n`): `flatStat n d s A` equals the
average of `localFlatStat n d s F A` over all `F ∈ affFinset n m`. -/
theorem flatStat_eq_avg_localFlatStat {n m d s : ℕ} (hdm : d ≤ m) (hmn : m ≤ n)
    (A : Finset (F2Vec n)) :
    flatStat n d s A =
      (∑ F ∈ affFinset n m, localFlatStat n d s F A) / ((affFinset n m).card : ℝ) := by
  classical
  have hpos_md : (0 : ℝ) < (affFinset m d).card := Nat.cast_pos.mpr (card_affFinset_pos hdm)
  have hpos_q_nat : 0 < (qBinom 2 (n - d) (m - d) : ℕ) :=
    Nat.qBinom_pos 2 (by omega : m - d ≤ n - d)
  have hpos_q : (0 : ℝ) < ((qBinom 2 (n - d) (m - d) : ℕ) : ℝ) := by exact_mod_cast hpos_q_nat
  let goodQ := (affFinset n d).filter (fun Q ↦ (A.filter (· ∈ Q)).card = s)
  have hcount_all :
      (affFinset n d).card * qBinom 2 (n - d) (m - d) =
        (affFinset n m).card * (affFinset m d).card := by
    calc (affFinset n d).card * qBinom 2 (n - d) (m - d)
        = ∑ Q ∈ affFinset n d, ((affFinset n m).filter (Q ≤ ·)).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun Q hQ ↦ (card_affFinset_le_filter_ge hdm hQ).symm
      _ = ∑ Q ∈ affFinset n d, ∑ F ∈ affFinset n m, if Q ≤ F then 1 else 0 := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ F ∈ affFinset n m, ∑ Q ∈ affFinset n d, if Q ≤ F then 1 else 0 := Finset.sum_comm
      _ = ∑ F ∈ affFinset n m, ((affFinset n d).filter (· ≤ F)).card := by
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          rw [Finset.card_filter]
      _ = (affFinset n m).card * (affFinset m d).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun F hF ↦ card_affFinset_filter_le_flat hF
  have hcount_good :
      goodQ.card * qBinom 2 (n - d) (m - d) =
        ∑ F ∈ affFinset n m,
          ((affFinset n d).filter (fun Q ↦ Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)).card := by
    calc goodQ.card * qBinom 2 (n - d) (m - d)
        = ∑ Q ∈ goodQ, ((affFinset n m).filter (Q ≤ ·)).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          exact (card_affFinset_le_filter_ge hdm (Finset.mem_filter.mp hQ).1).symm
      _ = ∑ Q ∈ goodQ, ∑ F ∈ affFinset n m, if Q ≤ F then 1 else 0 := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ F ∈ affFinset n m, ∑ Q ∈ goodQ, if Q ≤ F then 1 else 0 := Finset.sum_comm
      _ = ∑ F ∈ affFinset n m,
          ((affFinset n d).filter (fun Q ↦ Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)).card := by
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          rw [← Finset.card_filter]
          refine congrArg Finset.card (Finset.ext fun Q ↦ ?_)
          simp only [goodQ, Finset.mem_filter]
          tauto
  have hcount_all_r :
      ((affFinset n d).card : ℝ) * ((qBinom 2 (n - d) (m - d) : ℕ) : ℝ) =
        ((affFinset n m).card : ℝ) * ((affFinset m d).card : ℝ) := by
    exact_mod_cast hcount_all
  have hcount_good_r :
      (goodQ.card : ℝ) * ((qBinom 2 (n - d) (m - d) : ℕ) : ℝ) =
        ∑ F ∈ affFinset n m,
          (((affFinset n d).filter (fun Q ↦ Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)).card : ℝ) := by
    exact_mod_cast hcount_good
  have hsum_local :
      ∑ F ∈ affFinset n m,
        (((affFinset n d).filter (fun Q ↦ Q ≤ F ∧ (A.filter (· ∈ Q)).card = s)).card : ℝ) =
        (∑ F ∈ affFinset n m, localFlatStat n d s F A) * ((affFinset m d).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [localFlatStat_eq_div, card_affFinset_filter_le_flat hF, div_mul_cancel₀ _ hpos_md.ne']
  rw [flatStat_eq_div]
  change (goodQ.card : ℝ) / ((affFinset n d).card : ℝ) = _
  have h1 : (goodQ.card : ℝ) / ((affFinset n d).card : ℝ) =
      ((goodQ.card : ℝ) * ((qBinom 2 (n - d) (m - d) : ℕ) : ℝ)) /
        (((affFinset n d).card : ℝ) * ((qBinom 2 (n - d) (m - d) : ℕ) : ℝ)) := by
    rw [mul_div_mul_right _ _ hpos_q.ne']
  rw [h1, hcount_good_r, hsum_local, hcount_all_r, mul_div_mul_right _ _ hpos_md.ne']

/-- For `d ≤ m ≤ n`, `flatStat n d s A ≤ maxFlatStat m d s`. -/
theorem flatStat_le_maxFlatStat_of_le {n m d s : ℕ} (hdm : d ≤ m) (hmn : m ≤ n)
    (A : Finset (F2Vec n)) : flatStat n d s A ≤ maxFlatStat m d s := by
  rw [flatStat_eq_avg_localFlatStat hdm hmn A]
  have hpos : (0 : ℝ) < (affFinset n m).card := Nat.cast_pos.mpr (card_affFinset_pos hmn)
  rw [div_le_iff₀ hpos]
  calc ∑ F ∈ affFinset n m, localFlatStat n d s F A
      ≤ ∑ _F ∈ affFinset n m, maxFlatStat m d s :=
        Finset.sum_le_sum fun F hF ↦ localFlatStat_le_maxFlatStat hF A
    _ = maxFlatStat m d s * ((affFinset n m).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `maxFlatStat n d s` is antitone in `n` for `n ≥ d`. -/
theorem maxFlatStat_antitone {d s m n : ℕ} (hdm : d ≤ m) (hmn : m ≤ n) :
    maxFlatStat n d s ≤ maxFlatStat m d s :=
  maxFlatStat_le_iff.mpr fun A ↦ flatStat_le_maxFlatStat_of_le hdm hmn A

/-- `maxFlatStat n d s` converges to `flatLimit d s` as `n → ∞`. -/
theorem tendsto_maxFlatStat (d s : ℕ) :
    Tendsto (fun n ↦ maxFlatStat n d s) atTop (𝓝 (flatLimit d s)) := by
  have hanti : Antitone (fun k : ℕ ↦ maxFlatStat (d + k) d s) := fun a b hab ↦
    maxFlatStat_antitone (Nat.le_add_right d a) (Nat.add_le_add_left hab d)
  have hbdd : BddBelow (Set.range (fun k : ℕ ↦ maxFlatStat (d + k) d s)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact maxFlatStat_nonneg (d + k) d s⟩
  have hconv : Tendsto (fun k : ℕ ↦ maxFlatStat (d + k) d s) atTop (𝓝 (flatLimit d s)) :=
    tendsto_atTop_ciInf hanti hbdd
  refine (tendsto_add_atTop_iff_nat d).mp ?_
  simpa [Nat.add_comm d] using hconv

/-- For every `n ≥ d`, `flatLimit d s ≤ maxFlatStat n d s`. -/
theorem flatLimit_le_maxFlatStat {d s n : ℕ} (hdn : d ≤ n) :
    flatLimit d s ≤ maxFlatStat n d s := by
  have hbdd : BddBelow (Set.range (fun k : ℕ ↦ maxFlatStat (d + k) d s)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact maxFlatStat_nonneg (d + k) d s⟩
  have h := ciInf_le hbdd (n - d)
  rwa [Nat.add_sub_of_le hdn] at h

/-- `flatLimit d s` is nonnegative. -/
theorem flatLimit_nonneg (d s : ℕ) : 0 ≤ flatLimit d s :=
  le_ciInf fun k ↦ maxFlatStat_nonneg (d + k) d s

/-- `flatLimit d s` is at most `1`. -/
theorem flatLimit_le_one (d s : ℕ) : flatLimit d s ≤ 1 :=
  (flatLimit_le_maxFlatStat (le_refl d)).trans (maxFlatStat_le_one d d s)

/-- Complement symmetry for `flatLimit`: when `s ≤ 2 ^ d`,
`flatLimit d (2 ^ d - s) = flatLimit d s`. -/
theorem flatLimit_compl {d s : ℕ} (hs : s ≤ 2 ^ d) :
    flatLimit d (2 ^ d - s) = flatLimit d s := by
  simp only [flatLimit_def, maxFlatStat_compl hs]

end FlatAveraging

section SubcubeAveraging

/-- The number of $m$-subcubes in `subcubeFinset n m` containing a given $d$-subcube
`c ∈ subcubeFinset n d` (with `d ≤ m`) is `(n - d).choose (m - d)`. -/
theorem card_subcubeFinset_le_filter_ge {n m d : ℕ} (hdm : d ≤ m)
    {c : Subcube (Fin n)} (hc : c ∈ subcubeFinset n d) [DecidablePred (c ≤ ·)] :
    ((subcubeFinset n m).filter (c ≤ ·)).card = (n - d).choose (m - d) := by
  classical
  let σ : Finset (Fin n) := (Subcube.isFiniteDim_of_finite c).freeFinset
  have hσ_card : σ.card = d := by
    rw [(Subcube.isFiniteDim_of_finite c).card_freeFinset, mem_subcubeFinset.mp hc]
  let fixed : Finset (Fin n) := Finset.univ \ σ
  have hfixed_card : fixed.card = n - d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hσ_card]
  have hbij :
      ((subcubeFinset n m).filter (c ≤ ·)).card = (fixed.powersetCard (m - d)).card := by
    refine Finset.card_bij'
      (fun c' _ ↦ (Subcube.isFiniteDim_of_finite c').freeFinset \ σ)
      (fun τ _ ↦ ⟨fun i ↦ if i ∈ τ then none else c i⟩) ?_ ?_ ?_ ?_
    · intro c' hc'
      rw [Finset.mem_filter, mem_subcubeFinset] at hc'
      rw [Finset.mem_powersetCard]
      have hsub_free : σ ⊆ (Subcube.isFiniteDim_of_finite c').freeFinset := by
        intro i hi
        rw [Subcube.mem_freeFinset_iff] at hi ⊢
        exact Subcube.freeSet_mono hc'.2 hi
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_free,
        (Subcube.isFiniteDim_of_finite c').card_freeFinset, hc'.1, hσ_card]
    · intro τ hτ
      rw [Finset.mem_powersetCard] at hτ
      have hdisj : Disjoint σ τ := by
        rw [Finset.disjoint_right]
        intro i hiτ hiσ
        have hi := Finset.mem_sdiff.mp (hτ.1 hiτ)
        exact hi.2 hiσ
      let cτ : Subcube (Fin n) := ⟨fun i ↦ if i ∈ τ then none else c i⟩
      have hfree : (Subcube.isFiniteDim_of_finite cτ).freeFinset = σ ∪ τ := by
        ext i
        rw [Subcube.mem_freeFinset_iff, Finset.mem_union]
        change (if i ∈ τ then none else c i) = none ↔ i ∈ σ ∨ i ∈ τ
        rw [show i ∈ σ ↔ c i = none from
          Subcube.mem_freeFinset_iff (Subcube.isFiniteDim_of_finite c)]
        split_ifs with hi
        · exact iff_of_true rfl (Or.inr hi)
        · exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ (hi h').elim⟩
      rw [Finset.mem_filter, mem_subcubeFinset]
      refine ⟨?_, ?_⟩
      · rw [← (Subcube.isFiniteDim_of_finite cτ).card_freeFinset, hfree,
          Finset.card_union_of_disjoint hdisj, hσ_card, hτ.2]
        omega
      · intro i b hci
        change (if i ∈ τ then none else c i) = some b at hci
        split_ifs at hci
        exact hci
    · intro c' hc'
      rw [Finset.mem_filter, mem_subcubeFinset] at hc'
      have hcoeff : ∀ i,
          (if i ∈ (Subcube.isFiniteDim_of_finite c').freeFinset \ σ then none else c i) =
            c' i := by
        intro i
        split_ifs with hi
        · rw [Finset.mem_sdiff, Subcube.mem_freeFinset_iff] at hi
          exact hi.1.symm
        · rw [Finset.mem_sdiff, Subcube.mem_freeFinset_iff,
            show i ∈ σ ↔ c i = none from
              Subcube.mem_freeFinset_iff (Subcube.isFiniteDim_of_finite c)] at hi
          by_cases hiσ : c i = none
          · rw [hiσ]
            exact (Subcube.freeSet_mono hc'.2 hiσ).symm
          · have hc'ne : c' i ≠ none := fun h ↦ hi ⟨h, hiσ⟩
            obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hc'ne
            rw [hb, hc'.2 i b hb]
      ext i a
      change
        (if i ∈ (Subcube.isFiniteDim_of_finite c').freeFinset \ σ then none else c i) = some a ↔
          c' i = some a
      rw [hcoeff i]
    · intro τ hτ
      rw [Finset.mem_powersetCard] at hτ
      ext i
      rw [Finset.mem_sdiff, Subcube.mem_freeFinset_iff]
      change (if i ∈ τ then none else c i) = none ∧ i ∉ σ ↔ i ∈ τ
      constructor
      · rintro ⟨h1, h2⟩
        split_ifs at h1 with hi
        · exact hi
        · rw [Subcube.mem_freeFinset_iff] at h2
          exact (h2 h1).elim
      · intro hi
        have hnotσ : i ∉ σ := (Finset.mem_sdiff.mp (hτ.1 hi)).2
        refine ⟨?_, hnotσ⟩
        split_ifs
        rfl
  rw [hbij, Finset.card_powersetCard, hfixed_card]

private lemma card_filter_subcubeFinset_le_and_eq {n m d s : ℕ} {c : Subcube (Fin n)}
    (hc : c ∈ subcubeFinset n m) (A : Finset (F2Vec n))
    [DecidablePred (· ≤ c)]
    [DecidablePred (fun e : Subcube (Fin n) ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)] :
    ((subcubeFinset n d).filter (· ≤ c)).card = (subcubeFinset m d).card ∧
      ∃ B : Finset (F2Vec m),
        ((subcubeFinset n d).filter (fun e ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)).card =
          ((subcubeFinset m d).filter (fun e' ↦ (B ∩ subcubeToF2 m e').card = s)).card := by
  classical
  let σ : Finset (Fin n) := (Subcube.isFiniteDim_of_finite c).freeFinset
  have hσ_card : Fintype.card σ = m := by
    rw [Fintype.card_coe, (Subcube.isFiniteDim_of_finite c).card_freeFinset,
      mem_subcubeFinset.mp hc]
  let e : σ ≃ Fin m := Fintype.equivFinOfCardEq hσ_card
  let embed : Subcube (Fin m) → Subcube (Fin n) :=
    fun c' ↦ ⟨fun i ↦ if hi : i ∈ σ then c' (e ⟨i, hi⟩) else c i⟩
  have hembed_le : ∀ c' : Subcube (Fin m), embed c' ≤ c := by
    intro c' i b hci
    have hni : i ∉ σ := by simp [σ, Subcube.mem_freeFinset_iff, hci]
    change (if hi : i ∈ σ then c' (e ⟨i, hi⟩) else c i) = some b
    split_ifs
    exact hci
  have hembed_inj : Function.Injective embed := by
    intro c₁ c₂ h
    ext j a
    have hij := congrArg (fun d : Subcube (Fin n) ↦ d (e.symm j).1) h
    change (if hi : (e.symm j).1 ∈ σ then c₁ (e ⟨(e.symm j).1, hi⟩) else c (e.symm j).1) =
      (if hi : (e.symm j).1 ∈ σ then c₂ (e ⟨(e.symm j).1, hi⟩) else c (e.symm j).1) at hij
    split_ifs at hij with hmem
    · rw [e.apply_symm_apply] at hij
      rw [hij]
    · exact (hmem (e.symm j).2).elim
  have hembed_dim : ∀ c' : Subcube (Fin m), (embed c').dim = c'.dim := by
    intro c'
    have hfree :
        (Subcube.isFiniteDim_of_finite (embed c')).freeFinset =
          (Subcube.isFiniteDim_of_finite c').freeFinset.map
            ⟨fun j ↦ (e.symm j).1, Subtype.coe_injective.comp e.symm.injective⟩ := by
      ext i
      rw [Subcube.mem_freeFinset_iff, Finset.mem_map]
      change (if hi : i ∈ σ then c' (e ⟨i, hi⟩) else c i) = none ↔
        ∃ j ∈ (Subcube.isFiniteDim_of_finite c').freeFinset, (e.symm j).1 = i
      constructor
      · intro h
        split_ifs at h with hi
        · refine ⟨e ⟨i, hi⟩, (Subcube.mem_freeFinset_iff _).mpr h, ?_⟩
          simp
        · exact (hi ((Subcube.mem_freeFinset_iff _).mpr h)).elim
      · rintro ⟨j, hj, rfl⟩
        rw [Subcube.mem_freeFinset_iff] at hj
        split_ifs with hmem
        · rwa [e.apply_symm_apply]
        · exact (hmem (e.symm j).2).elim
    rw [← (Subcube.isFiniteDim_of_finite (embed c')).card_freeFinset, hfree, Finset.card_map,
      (Subcube.isFiniteDim_of_finite c').card_freeFinset]
  have hembed_mem : ∀ c' ∈ subcubeFinset m d, embed c' ∈ (subcubeFinset n d).filter (· ≤ c) := by
    intro c' hc'
    rw [Finset.mem_filter, mem_subcubeFinset, hembed_dim]
    exact ⟨mem_subcubeFinset.mp hc', hembed_le c'⟩
  let project : Subcube (Fin n) → Subcube (Fin m) := fun c₀ ↦ ⟨fun j ↦ c₀ (e.symm j).1⟩
  have hembed_project :
      ∀ {c₀ : Subcube (Fin n)}, c₀ ≤ c → embed (project c₀) = c₀ := by
    intro c₀ hc₀
    have hcoeff : ∀ i, (embed (project c₀)) i = c₀ i := by
      intro i
      change (if hi : i ∈ σ then c₀ (e.symm (e ⟨i, hi⟩)).1 else c i) = c₀ i
      split_ifs with hi
      · rw [e.symm_apply_apply]
      · rw [Subcube.mem_freeFinset_iff] at hi
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
        rw [hb, hc₀ i b hb]
    ext i a
    rw [hcoeff i]
  have hproject_mem :
      ∀ c₀ ∈ (subcubeFinset n d).filter (· ≤ c), project c₀ ∈ subcubeFinset m d := by
    intro c₀ hc₀
    rw [Finset.mem_filter, mem_subcubeFinset] at hc₀
    rw [mem_subcubeFinset, ← hembed_dim (project c₀), hembed_project hc₀.2, hc₀.1]
  have hcard_all : ((subcubeFinset n d).filter (· ≤ c)).card = (subcubeFinset m d).card := by
    refine Finset.card_bij' (fun c₀ _ ↦ project c₀) (fun c' _ ↦ embed c') ?_ ?_ ?_ ?_
    · exact hproject_mem
    · exact hembed_mem
    · intro c₀ hc₀
      exact hembed_project (Finset.mem_filter.mp hc₀).2
    · intro c' _
      have hcoeff : ∀ j, (project (embed c')) j = c' j := by
        intro j
        change (if hi : (e.symm j).1 ∈ σ then c' (e ⟨(e.symm j).1, hi⟩) else c (e.symm j).1) =
          c' j
        split_ifs with hmem
        · rw [e.apply_symm_apply]
        · exact (hmem (e.symm j).2).elim
      ext j a
      rw [hcoeff j]
  let x₀ : F2Vec n := BooleanFunction.boolFunEquivZMod2 (Fin n) c.lowerVertex
  let φ : F2Vec m → F2Vec n :=
    fun y i ↦ if hi : i ∈ σ then y (e ⟨i, hi⟩) else x₀ i
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ h
    ext j
    have hij := congr_fun h (e.symm j).1
    change (if hi : (e.symm j).1 ∈ σ then y₁ (e ⟨(e.symm j).1, hi⟩) else x₀ (e.symm j).1) =
      (if hi : (e.symm j).1 ∈ σ then y₂ (e ⟨(e.symm j).1, hi⟩) else x₀ (e.symm j).1) at hij
    split_ifs at hij with hmem
    · rwa [e.apply_symm_apply] at hij
    · exact (hmem (e.symm j).2).elim
  let B : Finset (F2Vec m) := Finset.univ.filter (fun y ↦ φ y ∈ A)
  have hφ_mem : ∀ (c' : Subcube (Fin m)) (y : F2Vec m),
      φ y ∈ subcubeToF2 n (embed c') ↔ y ∈ subcubeToF2 m c' := by
    intro c' y
    rw [mem_subcubeToF2_iff_forall, mem_subcubeToF2_iff_forall]
    constructor
    · intro h j b hcj
      have h1 := h (e.symm j).1 b
      change (if hi : (e.symm j).1 ∈ σ then c' (e ⟨(e.symm j).1, hi⟩) else c (e.symm j).1) =
          some b →
        (if hi : (e.symm j).1 ∈ σ then y (e ⟨(e.symm j).1, hi⟩) else x₀ (e.symm j).1) =
          BooleanFunction.boolEquivZMod2 b at h1
      split_ifs at h1 with hmem
      · rw [e.apply_symm_apply] at h1
        exact h1 hcj
      · exact (hmem (e.symm j).2).elim
    · intro h i b hi
      change (if h' : i ∈ σ then c' (e ⟨i, h'⟩) else c i) = some b at hi
      change (if h' : i ∈ σ then y (e ⟨i, h'⟩) else x₀ i) =
        BooleanFunction.boolEquivZMod2 b
      by_cases hσ : i ∈ σ
      · split_ifs at hi ⊢
        exact h (e ⟨i, hσ⟩) b hi
      · split_ifs at hi ⊢
        have hlow : c.lowerVertex i = b := c.lowerVertex_mem_verts i b hi
        rw [show x₀ i = BooleanFunction.boolEquivZMod2 (c.lowerVertex i) from rfl, hlow]
  have hφ_surj : ∀ (c' : Subcube (Fin m)) (z : F2Vec n),
      z ∈ subcubeToF2 n (embed c') → ∃ y : F2Vec m, φ y = z := by
    intro c' z hz
    refine ⟨fun j ↦ z (e.symm j).1, funext fun i ↦ ?_⟩
    change (if hi : i ∈ σ then z (e.symm (e ⟨i, hi⟩)).1 else x₀ i) = z i
    split_ifs with hσ
    · simp
    · have hσ' : c i ≠ none := by
        intro h
        exact hσ ((Subcube.mem_freeFinset_iff (Subcube.isFiniteDim_of_finite c)).mpr h)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hσ'
      have hmem : embed c' i = some b := by
        change (if hi : i ∈ σ then c' (e ⟨i, hi⟩) else c i) = some b
        split_ifs
        exact hb
      have hz_i := (mem_subcubeToF2_iff_forall.mp hz) i b hmem
      have hlow : c.lowerVertex i = b := c.lowerVertex_mem_verts i b hb
      rw [show x₀ i = BooleanFunction.boolEquivZMod2 (c.lowerVertex i) from rfl, hlow, hz_i]
  have hcard_inter : ∀ c' : Subcube (Fin m),
      (A ∩ subcubeToF2 n (embed c')).card = (B ∩ subcubeToF2 m c').card := by
    intro c'
    refine (Finset.card_bij (fun (y : F2Vec m) _ ↦ φ y) ?_ (fun _ _ _ _ h ↦ hφ_inj h) ?_).symm
    · intro y hy
      rw [Finset.mem_inter] at hy ⊢
      have hyB := Finset.mem_filter.mp hy.1
      exact ⟨hyB.2, (hφ_mem c' y).mpr hy.2⟩
    · intro z hz
      rw [Finset.mem_inter] at hz
      obtain ⟨y, rfl⟩ := hφ_surj c' z hz.2
      refine ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hz.1⟩,
        (hφ_mem c' y).mp hz.2⟩, rfl⟩
  refine ⟨hcard_all, B, ?_⟩
  refine Finset.card_bij' (fun c₀ _ ↦ project c₀) (fun c' _ ↦ embed c') ?_ ?_ ?_ ?_
  · intro c₀ hc₀
    rw [Finset.mem_filter] at hc₀ ⊢
    refine ⟨hproject_mem c₀ (Finset.mem_filter.mpr ⟨hc₀.1, hc₀.2.1⟩), ?_⟩
    rw [← hcard_inter, hembed_project hc₀.2.1, hc₀.2.2]
  · intro c' hc'
    rw [Finset.mem_filter] at hc' ⊢
    have he := hembed_mem c' hc'.1
    rw [Finset.mem_filter] at he
    refine ⟨he.1, he.2, ?_⟩
    rw [hcard_inter, hc'.2]
  · intro c₀ hc₀
    exact hembed_project (Finset.mem_filter.mp hc₀).2.1
  · intro c' _
    have hcoeff : ∀ j, (project (embed c')) j = c' j := by
      intro j
      change (if hi : (e.symm j).1 ∈ σ then c' (e ⟨(e.symm j).1, hi⟩) else c (e.symm j).1) = c' j
      split_ifs with hmem
      · rw [e.apply_symm_apply]
      · exact (hmem (e.symm j).2).elim
    ext j a
    rw [hcoeff j]

/-- The number of $d$-subcubes contained in an $m$-subcube `c ∈ subcubeFinset n m` equals
`(subcubeFinset m d).card`. -/
theorem card_subcubeFinset_filter_le {n m d : ℕ} {c : Subcube (Fin n)}
    (hc : c ∈ subcubeFinset n m) [DecidablePred (· ≤ c)] :
    ((subcubeFinset n d).filter (· ≤ c)).card = (subcubeFinset m d).card := by
  classical
  convert (card_filter_subcubeFinset_le_and_eq (d := d) (s := 0) hc ∅).1

/-- For every $m$-subcube `c ∈ subcubeFinset n m` and subset `A : Finset (F2Vec n)`, there exists
`B : Finset (F2Vec m)` such that `localSubcubeStat n d s c A = subcubeStat m d s B`. -/
theorem localSubcubeStat_eq_subcubeStat {n m d s : ℕ} {c : Subcube (Fin n)}
    (hc : c ∈ subcubeFinset n m) (A : Finset (F2Vec n)) :
    ∃ B : Finset (F2Vec m), localSubcubeStat n d s c A = subcubeStat m d s B := by
  classical
  obtain ⟨h1, B, h2⟩ := card_filter_subcubeFinset_le_and_eq (d := d) (s := s) hc A
  refine ⟨B, ?_⟩
  rw [localSubcubeStat_eq_div, subcubeStat_eq_div, h1]
  convert congrArg (fun k : ℕ ↦ (k : ℝ) / ((subcubeFinset m d).card : ℝ)) h2

/-- For every $m$-subcube `c ∈ subcubeFinset n m`,
`localSubcubeStat n d s c A ≤ maxSubcubeStat m d s`. -/
theorem localSubcubeStat_le_maxSubcubeStat {n m d s : ℕ} {c : Subcube (Fin n)}
    (hc : c ∈ subcubeFinset n m) (A : Finset (F2Vec n)) :
    localSubcubeStat n d s c A ≤ maxSubcubeStat m d s := by
  obtain ⟨B, hB⟩ := localSubcubeStat_eq_subcubeStat hc A
  rw [hB]
  exact subcubeStat_le_maxSubcubeStat m d s B

/-- Averaging identity over intermediate $m$-subcubes (`d ≤ m ≤ n`): `subcubeStat n d s A` equals
the average of `localSubcubeStat n d s c A` over all `c ∈ subcubeFinset n m`. -/
theorem subcubeStat_eq_avg_localSubcubeStat {n m d s : ℕ} (hdm : d ≤ m) (hmn : m ≤ n)
    (A : Finset (F2Vec n)) :
    subcubeStat n d s A =
      (∑ c ∈ subcubeFinset n m, localSubcubeStat n d s c A) / ((subcubeFinset n m).card : ℝ) := by
  classical
  have hpos_nm : (0 : ℝ) < (subcubeFinset n m).card := Nat.cast_pos.mpr (card_subcubeFinset_pos hmn)
  have hpos_md : (0 : ℝ) < (subcubeFinset m d).card := Nat.cast_pos.mpr (card_subcubeFinset_pos hdm)
  have hpos_ch : (0 : ℝ) < (n - d).choose (m - d) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : m - d ≤ n - d))
  let goodC := (subcubeFinset n d).filter (fun e ↦ (A ∩ subcubeToF2 n e).card = s)
  have hcount_all :
      (subcubeFinset n d).card * (n - d).choose (m - d) =
        (subcubeFinset n m).card * (subcubeFinset m d).card := by
    calc (subcubeFinset n d).card * (n - d).choose (m - d)
        = ∑ e ∈ subcubeFinset n d, ((subcubeFinset n m).filter (e ≤ ·)).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun e he ↦ (card_subcubeFinset_le_filter_ge hdm he).symm
      _ = ∑ e ∈ subcubeFinset n d, ∑ c ∈ subcubeFinset n m, if e ≤ c then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ c ∈ subcubeFinset n m, ∑ e ∈ subcubeFinset n d, if e ≤ c then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ c ∈ subcubeFinset n m, ((subcubeFinset n d).filter (· ≤ c)).card := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.card_filter]
      _ = (subcubeFinset n m).card * (subcubeFinset m d).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun c hc ↦ card_subcubeFinset_filter_le hc
  have hcount_good :
      goodC.card * (n - d).choose (m - d) =
        ∑ c ∈ subcubeFinset n m,
          ((subcubeFinset n d).filter (fun e ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)).card := by
    calc goodC.card * (n - d).choose (m - d)
        = ∑ e ∈ goodC, ((subcubeFinset n m).filter (e ≤ ·)).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          exact (card_subcubeFinset_le_filter_ge hdm (Finset.mem_filter.mp he).1).symm
      _ = ∑ e ∈ goodC, ∑ c ∈ subcubeFinset n m, if e ≤ c then 1 else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ c ∈ subcubeFinset n m, ∑ e ∈ goodC, if e ≤ c then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ subcubeFinset n m,
          ((subcubeFinset n d).filter (fun e ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)).card := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.card_filter]
          refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
          simp only [goodC, Finset.mem_filter]
          tauto
  have hcount_all_r :
      ((subcubeFinset n d).card : ℝ) * ((n - d).choose (m - d) : ℝ) =
        ((subcubeFinset n m).card : ℝ) * ((subcubeFinset m d).card : ℝ) := by
    exact_mod_cast hcount_all
  have hcount_good_r :
      (goodC.card : ℝ) * ((n - d).choose (m - d) : ℝ) =
        ∑ c ∈ subcubeFinset n m,
          (((subcubeFinset n d).filter
            (fun e ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)).card : ℝ) := by
    exact_mod_cast hcount_good
  have hsum_local :
      ∑ c ∈ subcubeFinset n m,
        (((subcubeFinset n d).filter
          (fun e ↦ e ≤ c ∧ (A ∩ subcubeToF2 n e).card = s)).card : ℝ) =
        (∑ c ∈ subcubeFinset n m, localSubcubeStat n d s c A) * ((subcubeFinset m d).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [localSubcubeStat_eq_div, card_subcubeFinset_filter_le hc, div_mul_cancel₀ _ hpos_md.ne']
  rw [subcubeStat_eq_div]
  change (goodC.card : ℝ) / ((subcubeFinset n d).card : ℝ) = _
  have h1 : (goodC.card : ℝ) / ((subcubeFinset n d).card : ℝ) =
      ((goodC.card : ℝ) * ((n - d).choose (m - d) : ℝ)) /
        (((subcubeFinset n d).card : ℝ) * ((n - d).choose (m - d) : ℝ)) := by
    rw [mul_div_mul_right _ _ hpos_ch.ne']
  rw [h1, hcount_good_r, hsum_local, hcount_all_r, mul_div_mul_right _ _ hpos_md.ne']

/-- For `d ≤ m ≤ n`, `subcubeStat n d s A ≤ maxSubcubeStat m d s`. -/
theorem subcubeStat_le_maxSubcubeStat_of_le {n m d s : ℕ} (hdm : d ≤ m) (hmn : m ≤ n)
    (A : Finset (F2Vec n)) : subcubeStat n d s A ≤ maxSubcubeStat m d s := by
  rw [subcubeStat_eq_avg_localSubcubeStat hdm hmn A]
  have hpos : (0 : ℝ) < (subcubeFinset n m).card := Nat.cast_pos.mpr (card_subcubeFinset_pos hmn)
  rw [div_le_iff₀ hpos]
  calc ∑ c ∈ subcubeFinset n m, localSubcubeStat n d s c A
      ≤ ∑ _c ∈ subcubeFinset n m, maxSubcubeStat m d s :=
        Finset.sum_le_sum fun c hc ↦ localSubcubeStat_le_maxSubcubeStat hc A
    _ = maxSubcubeStat m d s * ((subcubeFinset n m).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `maxSubcubeStat n d s` is antitone in `n` for `n ≥ d`. -/
theorem maxSubcubeStat_antitone {d s m n : ℕ} (hdm : d ≤ m) (hmn : m ≤ n) :
    maxSubcubeStat n d s ≤ maxSubcubeStat m d s :=
  maxSubcubeStat_le_iff.mpr fun A ↦ subcubeStat_le_maxSubcubeStat_of_le hdm hmn A

/-- `maxSubcubeStat n d s` converges to `subcubeLimit d s` as `n → ∞`. -/
theorem tendsto_maxSubcubeStat (d s : ℕ) :
    Tendsto (fun n ↦ maxSubcubeStat n d s) atTop (𝓝 (subcubeLimit d s)) := by
  have hanti : Antitone (fun k : ℕ ↦ maxSubcubeStat (d + k) d s) := fun a b hab ↦
    maxSubcubeStat_antitone (Nat.le_add_right d a) (Nat.add_le_add_left hab d)
  have hbdd : BddBelow (Set.range (fun k : ℕ ↦ maxSubcubeStat (d + k) d s)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact maxSubcubeStat_nonneg (d + k) d s⟩
  have hconv : Tendsto (fun k : ℕ ↦ maxSubcubeStat (d + k) d s) atTop (𝓝 (subcubeLimit d s)) :=
    tendsto_atTop_ciInf hanti hbdd
  refine (tendsto_add_atTop_iff_nat d).mp ?_
  simpa [Nat.add_comm d] using hconv

/-- For every `n ≥ d`, `subcubeLimit d s ≤ maxSubcubeStat n d s`. -/
theorem subcubeLimit_le_maxSubcubeStat {d s n : ℕ} (hdn : d ≤ n) :
    subcubeLimit d s ≤ maxSubcubeStat n d s := by
  have hbdd : BddBelow (Set.range (fun k : ℕ ↦ maxSubcubeStat (d + k) d s)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact maxSubcubeStat_nonneg (d + k) d s⟩
  have h := ciInf_le hbdd (n - d)
  rwa [Nat.add_sub_of_le hdn] at h

/-- `subcubeLimit d s` is nonnegative. -/
theorem subcubeLimit_nonneg (d s : ℕ) : 0 ≤ subcubeLimit d s :=
  le_ciInf fun k ↦ maxSubcubeStat_nonneg (d + k) d s

/-- `subcubeLimit d s` is at most `1`. -/
theorem subcubeLimit_le_one (d s : ℕ) : subcubeLimit d s ≤ 1 :=
  (subcubeLimit_le_maxSubcubeStat (le_refl d)).trans (maxSubcubeStat_le_one d d s)

/-- Complement symmetry for `subcubeLimit`: when `s ≤ 2 ^ d`,
`subcubeLimit d (2 ^ d - s) = subcubeLimit d s`. -/
theorem subcubeLimit_compl {d s : ℕ} (hs : s ≤ 2 ^ d) :
    subcubeLimit d (2 ^ d - s) = subcubeLimit d s := by
  simp only [subcubeLimit_def, maxSubcubeStat_compl hs]

end SubcubeAveraging

section FlatVsSubcube

/-- The affine automorphism group `F2Vec n ≃ᵃ[ZMod 2] F2Vec n` acts transitively on
`affFinset n d`. -/
theorem exists_affineEquiv_map_eq {n d : ℕ} {Q₁ Q₂ : AffineSubspace (ZMod 2) (F2Vec n)}
    (hQ₁ : Q₁ ∈ affFinset n d) (hQ₂ : Q₂ ∈ affFinset n d) :
    ∃ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n, Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q₂ := by
  obtain ⟨⟨p₁, hp₁⟩, hdim₁⟩ := mem_affFinset.mp hQ₁
  obtain ⟨⟨p₂, hp₂⟩, hdim₂⟩ := mem_affFinset.mp hQ₂
  let f : Q₁.direction ≃ₗ[ZMod 2] Q₂.direction :=
    LinearEquiv.ofFinrankEq Q₁.direction Q₂.direction (hdim₁.trans hdim₂.symm)
  obtain ⟨L, hL⟩ := Submodule.exists_linearEquiv_restrict_eq f
  let g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n := AffineEquiv.ofLinearEquiv L p₁ p₂
  refine ⟨g, AffineSubspace.ext_of_direction_eq ?_ ⟨p₂, ?_, hp₂⟩⟩
  · rw [AffineSubspace.map_direction]
    ext y
    simp only [Submodule.mem_map, AffineEquiv.coe_linear, AffineEquiv.linear_ofLinearEquiv, g]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change L x ∈ Q₂.direction
      rw [← hL ⟨x, hx⟩]
      exact (f ⟨x, hx⟩).2
    · intro hy
      refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
      change L (f.symm ⟨y, hy⟩ : F2Vec n) = y
      rw [← hL (f.symm ⟨y, hy⟩)]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)
  · refine AffineSubspace.mem_map.mpr ⟨p₁, hp₁, ?_⟩
    simp [g]

/-- For `d ≤ n` and any `A : Finset (F2Vec n)`, `flatStat n d s A ≤ maxSubcubeStat n d s`. -/
theorem flatStat_le_maxSubcubeStat {n d s : ℕ} (hdn : d ≤ n) (A : Finset (F2Vec n)) :
    flatStat n d s A ≤ maxSubcubeStat n d s := by
  classical
  let _ : Fintype (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) :=
    Fintype.ofInjective (fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦ (g : F2Vec n → F2Vec n))
      AffineEquiv.coeFn_injective
  have hposG : (0 : ℝ) < Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hposSub : (0 : ℝ) < (subcubeFinset n d).card :=
    Nat.cast_pos.mpr (card_subcubeFinset_pos hdn)
  have hposAff : (0 : ℝ) < (affFinset n d).card :=
    Nat.cast_pos.mpr (card_affFinset_pos hdn)
  let ind : AffineSubspace (ZMod 2) (F2Vec n) → ℝ :=
    fun Q ↦ if (A.filter (· ∈ Q)).card = s then 1 else 0
  have hmap_aff : ∀ (Q₁ : AffineSubspace (ZMod 2) (F2Vec n)) (g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n),
      Q₁ ∈ affFinset n d → Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) ∈ affFinset n d := by
    intro Q₁ g hQ₁
    obtain ⟨⟨p, hp⟩, hdim⟩ := mem_affFinset.mp hQ₁
    rw [mem_affFinset]
    refine ⟨⟨g p, AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩⟩, ?_⟩
    rw [AffineSubspace.map_direction, AffineEquiv.coe_linear,
      (Submodule.equivMapOfInjective (g.linear : F2Vec n →ₗ[ZMod 2] F2Vec n)
        g.linear.injective Q₁.direction).symm.finrank_eq, hdim]
  have hstabilizer_eq : ∀ {Q₁ Q₂ : AffineSubspace (ZMod 2) (F2Vec n)},
      Q₁ ∈ affFinset n d → Q₂ ∈ affFinset n d →
      (Finset.univ.filter fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦
        Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q₂).card =
        (Finset.univ.filter fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦
          Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q₁).card := by
    intro Q₁ Q₂ hQ₁ hQ₂
    obtain ⟨h, hh⟩ := exists_affineEquiv_map_eq hQ₁ hQ₂
    refine Finset.card_bij' (fun g _ ↦ h.symm * g) (fun g _ ↦ h * g) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change Q₁.map ((h.symm * g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q₁
      rw [AffineEquiv.mul_def, AffineEquiv.coe_trans_to_affineMap, ← AffineSubspace.map_map,
        hg.2, ← hh, AffineSubspace.map_map]
      ext y
      simp
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change Q₁.map ((h * g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q₂
      rw [AffineEquiv.mul_def, AffineEquiv.coe_trans_to_affineMap, ← AffineSubspace.map_map,
        hg.2, hh]
    · intro g _
      ext x
      simp
    · intro g _
      ext x
      simp
  have horbit_sum : ∀ {Q₁ : AffineSubspace (ZMod 2) (F2Vec n)}, Q₁ ∈ affFinset n d →
      (∑ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n, ind (Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n))) /
        (Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : ℝ) = flatStat n d s A := by
    intro Q₁ hQ₁
    let stabCard := (Finset.univ.filter fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦
      Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q₁).card
    have hstab_pos : (0 : ℝ) < stabCard := by
      refine Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
      ext y
      simp
    have hcardG :
        Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) = (affFinset n d).card * stabCard := by
      rw [← Finset.card_univ]
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (F2Vec n ≃ᵃ[ZMod 2] F2Vec n)))
        (t := affFinset n d)
        (f := fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦ Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n))
        (fun g _ ↦ hmap_aff Q₁ g hQ₁)
      rw [hpart]
      have hsum :
          ∑ Q ∈ affFinset n d,
            ((Finset.univ : Finset (F2Vec n ≃ᵃ[ZMod 2] F2Vec n)).filter
              (fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦
                Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q)).card =
            ∑ _Q ∈ affFinset n d, stabCard :=
        Finset.sum_congr rfl fun Q hQ ↦ hstabilizer_eq hQ₁ hQ
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumG :
        ∑ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n, ind (Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n)) =
          (stabCard : ℝ) * ∑ Q ∈ affFinset n d, ind Q := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (F2Vec n ≃ᵃ[ZMod 2] F2Vec n)))
        (t := affFinset n d)
        (g := fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦ Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n))
        (fun g _ ↦ hmap_aff Q₁ g hQ₁)
        (f := fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦
          ind (Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n)))
      rw [← hfib]
      have hcongr :
          ∑ Q ∈ affFinset n d,
            ∑ g ∈ Finset.univ.filter (fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦
              Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q),
              ind (Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n)) =
            ∑ Q ∈ affFinset n d, (stabCard : ℝ) * ind Q := by
        refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        have hinner :
            ∑ g ∈ Finset.univ.filter (fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦
              Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q),
              ind (Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n)) =
              ∑ _g ∈ Finset.univ.filter (fun g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n ↦
                Q₁.map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n) = Q), ind Q :=
          Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
        rw [hinner, Finset.sum_const, nsmul_eq_mul, hstabilizer_eq hQ₁ hQ]
      rw [hcongr, ← Finset.mul_sum]
    have hflat_ind :
        flatStat n d s A = (∑ Q ∈ affFinset n d, ind Q) / ((affFinset n d).card : ℝ) := by
      rw [flatStat_eq_div]
      congr 1
      simp only [ind, Finset.sum_boole]
    rw [hsumG, hcardG, Nat.cast_mul, mul_comm ((affFinset n d).card : ℝ) (stabCard : ℝ),
      mul_div_mul_left _ _ hstab_pos.ne', hflat_ind]
  have hinter_eq : ∀ (g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n) (c : Subcube (Fin n)),
      (A.filter (· ∈ (subcubeToAff n c).map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n))).card =
        (A.map g.symm.toEquiv.toEmbedding ∩ subcubeToF2 n c).card := by
    intro g c
    refine Finset.card_bij (fun y _ ↦ g.symm y) ?_ (fun _ _ _ _ h ↦ g.symm.injective h) ?_
    · intro y hy
      simp only [Finset.mem_filter, AffineSubspace.mem_map, AffineEquiv.coe_coe] at hy
      obtain ⟨hyA, x, hxc, rfl⟩ := hy
      rw [Finset.mem_inter, Finset.mem_map]
      refine ⟨⟨g x, hyA, by simp⟩, ?_⟩
      simpa using mem_subcubeToAff_iff.mp hxc
    · intro x hx
      rw [Finset.mem_inter, Finset.mem_map] at hx
      obtain ⟨⟨y, hyA, rfl⟩, hxc⟩ := hx
      refine ⟨y, Finset.mem_filter.mpr ⟨hyA, AffineSubspace.mem_map.mpr
        ⟨g.symm y, mem_subcubeToAff_iff.mpr hxc, by simp⟩⟩, rfl⟩
  have havg_eq :
      ((subcubeFinset n d).card : ℝ) * flatStat n d s A =
        (∑ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n,
          ((subcubeFinset n d).card : ℝ) *
            subcubeStat n d s (A.map g.symm.toEquiv.toEmbedding)) /
          (Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : ℝ) := by
    calc ((subcubeFinset n d).card : ℝ) * flatStat n d s A
        = ∑ c ∈ subcubeFinset n d, flatStat n d s A := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ c ∈ subcubeFinset n d,
            (∑ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n,
              ind ((subcubeToAff n c).map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n))) /
              (Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : ℝ) :=
          Finset.sum_congr rfl fun c hc ↦ (horbit_sum (subcubeToAff_mem_affFinset hc)).symm
      _ = (∑ c ∈ subcubeFinset n d, ∑ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n,
            ind ((subcubeToAff n c).map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n))) /
            (Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : ℝ) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ = (∑ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n, ∑ c ∈ subcubeFinset n d,
            ind ((subcubeToAff n c).map (g : F2Vec n →ᵃ[ZMod 2] F2Vec n))) /
            (Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : ℝ) := by
          rw [Finset.sum_comm]
      _ = (∑ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n,
            ((subcubeFinset n d).card : ℝ) *
              subcubeStat n d s (A.map g.symm.toEquiv.toEmbedding)) /
            (Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [subcubeStat_eq_div, mul_div_cancel₀ _ hposSub.ne']
          simp only [ind, hinter_eq, Finset.sum_boole]
  have havg_le :
      ((subcubeFinset n d).card : ℝ) * flatStat n d s A ≤
        ((subcubeFinset n d).card : ℝ) * maxSubcubeStat n d s := by
    rw [havg_eq, div_le_iff₀ hposG]
    calc ∑ g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n,
          ((subcubeFinset n d).card : ℝ) *
            subcubeStat n d s (A.map g.symm.toEquiv.toEmbedding)
        ≤ ∑ _g : F2Vec n ≃ᵃ[ZMod 2] F2Vec n,
            ((subcubeFinset n d).card : ℝ) * maxSubcubeStat n d s :=
          Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
            (subcubeStat_le_maxSubcubeStat n d s _) hposSub.le
      _ = ((subcubeFinset n d).card : ℝ) * maxSubcubeStat n d s *
            (Fintype.card (F2Vec n ≃ᵃ[ZMod 2] F2Vec n) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact le_of_mul_le_mul_left havg_le hposSub

/-- For `d ≤ n`, `maxFlatStat n d s ≤ maxSubcubeStat n d s`. -/
theorem maxFlatStat_le_maxSubcubeStat {n d s : ℕ} (hdn : d ≤ n) :
    maxFlatStat n d s ≤ maxSubcubeStat n d s :=
  maxFlatStat_le_iff.mpr fun A ↦ flatStat_le_maxSubcubeStat hdn A

/-- The asymptotic affine $d$-flat statistic is bounded above by the asymptotic axis-aligned
$d$-subcube statistic: $\lambda^*(d, s) \le \lambda(d, s)$. -/
theorem flatLimit_le_subcubeLimit {d s : ℕ} : flatLimit d s ≤ subcubeLimit d s :=
  le_of_tendsto_of_tendsto (tendsto_maxFlatStat d s) (tendsto_maxSubcubeStat d s)
    (Filter.eventually_atTop.mpr ⟨d, fun _m hm ↦ maxFlatStat_le_maxSubcubeStat hm⟩)

end FlatVsSubcube

end Papers.arxiv_2604_13402
