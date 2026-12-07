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

public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2609_25457.CoveringModel

import Mathlib.Data.Nat.ChineseRemainder
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Chinese Remainder Equivalences and Finite-Pattern Lattice Densities

Formalizes Chinese remainder equivalences for prime-power residue systems on $\mathbb{Z}^d$ and
Proposition `\label{prop:patterns}` (existence of symmetric-box lattice densities for finite
divisibility patterns and agreement with the Haar product probabilities and Euler products, plus
$\mathrm{dens}(\mathcal{V}_{d,r}) = \zeta(dr)^{-1}$) from Section 2 of Francesco Cellarosi,
*Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Prime sets & Chinese remainder**: `primesUpTo`, `mem_primesUpTo_iff`, `prod_primeSet_pos`,
  `crtPrimeSetEquiv`, `crtPrimeSetEquiv_intCast`.
- **Finite-pattern densities**: `hasLatDensity_patternAvoid`,
  `hasLatDensity_patternSet_and_eq_modelProb`, `hasLatDensity_rFreeSet`,
  `modelProb_zero_mem_randomRFree`, `hasLatDensity_nonRFreeSet`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{prop:patterns}` (`\label{eq:pattern-set}`, L938–964):
  `hasLatDensity_patternAvoid`, `hasLatDensity_patternSet_and_eq_modelProb`,
  `hasLatDensity_rFreeSet`, `modelProb_zero_mem_randomRFree`, `hasLatDensity_nonRFreeSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Function Topology

/-! ### Prime finsets and Chinese remainder equivalence -/

section ChineseRemainder

/-- The `Finset` of primes $p \le Y$ in `Nat.Primes`. -/
noncomputable def primesUpTo (Y : ℕ) : Finset Nat.Primes :=
  (Nat.primesLE Y).attach.map
    ⟨fun p : {n // n ∈ Nat.primesLE Y} ↦ (⟨p.1, Nat.prime_of_mem_primesLE p.2⟩ : Nat.Primes),
      fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩

theorem primesUpTo_def (Y : ℕ) : primesUpTo Y =
    (Nat.primesLE Y).attach.map
      ⟨fun p : {n // n ∈ Nat.primesLE Y} ↦ (⟨p.1, Nat.prime_of_mem_primesLE p.2⟩ : Nat.Primes),
        fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩ := by rfl

@[simp, grind =]
theorem mem_primesUpTo_iff {Y : ℕ} {p : Nat.Primes} : p ∈ primesUpTo Y ↔ (p : ℕ) ≤ Y := by
  simp only [primesUpTo, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, hn, h⟩ ↦ h ▸ (Nat.mem_primesLE.mp hn).1,
    fun hp ↦ ⟨p.1, Nat.mem_primesLE.mpr ⟨hp, p.2⟩, rfl⟩⟩

/-- Positivity of $\prod_{p \in S} p^r$ for any finite set of primes $S$. -/
theorem prod_primeSet_pos (r : ℕ) (S : Finset Nat.Primes) : 0 < ∏ p ∈ S, (p : ℕ) ^ r :=
  Finset.prod_pos fun p _ ↦ pow_pos p.prop.pos r

/-- Chinese remainder equivalence $(\mathbb{Z}/(\prod_{p \in S} p^r)\mathbb{Z})^d \simeq
\prod_{p \in S} (\mathbb{Z}/p^r\mathbb{Z})^d$ for any finite set of primes $S$. -/
noncomputable def crtPrimeSetEquiv (d r : ℕ) (S : Finset Nat.Primes) :
    (Fin d → ZMod (∏ p ∈ S, (p : ℕ) ^ r)) ≃ (∀ p : S, PrimeCoord d r p.1) := by
  let M : ℕ := ∏ p ∈ S, (p : ℕ) ^ r
  have : NeZero M := ⟨(prod_primeSet_pos r S).ne'⟩
  have (p : S) : NeZero ((p.1 : ℕ) ^ r) := ⟨pow_ne_zero r p.1.prop.ne_zero⟩
  let toFun (z : ZMod M) (p : S) : ZMod ((p.1 : ℕ) ^ r) :=
    ZMod.castHom (Finset.dvd_prod_of_mem _ p.2) _ z
  have hsurj : Function.Surjective toFun := fun f ↦ by
    let a (p : Nat.Primes) : ℕ := if hp : p ∈ S then (f ⟨p, hp⟩).val else 0
    let s (p : Nat.Primes) : ℕ := (p : ℕ) ^ r
    have hcop : Set.Pairwise (S : Set Nat.Primes) (Nat.Coprime on s) :=
      fun p _ q _ hpq ↦
        ((Nat.coprime_primes p.2 q.2).mpr fun heq ↦ hpq (Subtype.ext heq)).pow r r
    let k := Nat.chineseRemainderOfFinset a s S
      (fun p _ ↦ pow_ne_zero r p.prop.ne_zero) hcop
    refine ⟨(k.1 : ZMod M), funext fun p ↦ ?_⟩
    change ZMod.castHom (Finset.dvd_prod_of_mem _ p.2) _ (k.1 : ZMod M) = f p
    rw [map_natCast, (ZMod.natCast_eq_natCast_iff k.1 (a p.1) ((p.1 : ℕ) ^ r)).mpr (k.2 p.1 p.2)]
    simp [a, p.2]
  have hcard :
      Fintype.card (ZMod M) = Fintype.card (∀ p : S, ZMod ((p.1 : ℕ) ^ r)) := by
    rw [ZMod.card M, Fintype.card_pi]; symm
    calc ∏ p : S, Fintype.card (ZMod ((p.1 : ℕ) ^ r))
        = ∏ p : S, (p.1 : ℕ) ^ r := Finset.prod_congr rfl fun p _ ↦ ZMod.card _
      _ = M := Finset.prod_coe_sort S (fun p ↦ (p : ℕ) ^ r)
  let e0 := Equiv.ofBijective toFun ((Fintype.bijective_iff_surjective_and_card toFun).mpr
    ⟨hsurj, hcard⟩)
  exact (Equiv.piCongrRight (fun _ : Fin d ↦ e0)).trans (Equiv.piComm _)

@[simp]
theorem crtPrimeSetEquiv_intCast {d r : ℕ} {S : Finset Nat.Primes} (t : Fin d → ℤ) (p : S)
    (i : Fin d) :
    crtPrimeSetEquiv d r S (fun j ↦ (t j : ZMod (∏ q ∈ S, (q : ℕ) ^ r))) p i =
      (t i : ZMod ((p.1 : ℕ) ^ r)) :=
  map_intCast (ZMod.castHom (Finset.dvd_prod_of_mem _ p.2) _) (t i)

end ChineseRemainder

/-! ### Lattice density of finite patterns -/

section PatternDensity

private def badClassFinset (d r : ℕ) (U : Finset (Fin d → ℤ)) (p : Nat.Primes) :
    Finset (PrimeCoord d r p) := U.image (fun x i ↦ (x i : ZMod ((p : ℕ) ^ r)))

private lemma hasLatDensity_zeroCoset {d M : ℕ} (hM : 0 < M) :
    HasLatDensity d {t : Fin d → ℤ | ∀ i : Fin d, (M : ℤ) ∣ t i} (((M : ℝ) ^ d)⁻¹) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_posZ : (0 : ℤ) < (M : ℤ) := by omega
  let f (k : Fin d → ℤ) (i : Fin d) : ℤ := (M : ℤ) * k i
  have hf_inj : Function.Injective f := fun _ _ h ↦
    funext fun i ↦ mul_left_cancel₀ hM_posZ.ne' (congrFun h i)
  have hratio (X : ℕ) :
      ({t : Fin d → ℤ | ∀ i : Fin d, (M : ℤ) ∣ t i} ∩ boxSet d X).ncard =
        (2 * (X / M) + 1) ^ d := by
    have heq : {t : Fin d → ℤ | ∀ i : Fin d, (M : ℤ) ∣ t i} ∩ boxSet d X =
        f '' boxSet d (X / M) := by
      ext t; constructor
      · rintro ⟨hdvd, hbox⟩
        refine ⟨fun i ↦ t i / (M : ℤ), mem_boxSet_iff.mpr fun i ↦ ?_,
          funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)⟩
        have hti := mem_boxSet_iff.mp hbox i
        have hmul : (M : ℤ) * (t i / (M : ℤ)) = t i := Int.mul_ediv_cancel' (hdvd i)
        have hdiv : (M : ℤ) * (X / M : ℕ) + (X % M : ℕ) = X := by
          exact_mod_cast Nat.div_add_mod X M
        have hrem : ((X % M : ℕ) : ℤ) < M := by exact_mod_cast Nat.mod_lt X hM
        have h1 : (M : ℤ) * (t i / (M : ℤ)) < (M : ℤ) * (((X / M : ℕ) : ℤ) + 1) := by linarith
        have h2 : (M : ℤ) * (-((X / M : ℕ) : ℤ) - 1) < (M : ℤ) * (t i / (M : ℤ)) := by linarith
        have h1' : t i / (M : ℤ) < ((X / M : ℕ) : ℤ) + 1 := by nlinarith
        have h2' : -((X / M : ℕ) : ℤ) - 1 < t i / (M : ℤ) := by nlinarith
        omega
      · rintro ⟨k, hk, rfl⟩
        refine ⟨fun i ↦ dvd_mul_right _ _, mem_boxSet_iff.mpr fun i ↦ ?_⟩
        have hki := mem_boxSet_iff.mp hk i
        have hle : (M : ℤ) * (X / M : ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X M
        constructor <;> nlinarith
    rw [heq, Set.ncard_image_of_injective _ hf_inj, boxSet_def, Set.ncard_coe_finset,
      card_boxFinset]
  have hlin (c : ℝ) : Tendsto (fun X : ℕ ↦ (2 * ((X : ℝ) / M + c) + 1) / (2 * (X : ℝ) + 1))
      atTop (𝓝 (M : ℝ)⁻¹) := by
    have hrew (X : ℕ) : (2 * ((X : ℝ) / M + c) + 1) / (2 * (X : ℝ) + 1) =
        (M : ℝ)⁻¹ + (2 * c + 1 - (M : ℝ)⁻¹) / (2 * (X : ℝ) + 1) := by
      have : (2 * (X : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hM_pos.ne']; ring
    simp_rw [hrew]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds))
  have hlim_base :
      Tendsto (fun X : ℕ ↦ (2 * ((X / M : ℕ) : ℝ) + 1) / (2 * (X : ℝ) + 1))
        atTop (𝓝 (M : ℝ)⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hlin (-1)) (hlin 0) ?_ ?_ <;> intro X
    · have h1 : X < M * (X / M) + M := by
        have := Nat.div_add_mod X M; have := Nat.mod_lt X hM; omega
      have h1R : (X : ℝ) ≤ (M : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by linarith : X ≤ M * (X / M + 1))
      have hdiv_lt : (X : ℝ) / M + (-1) ≤ ((X / M : ℕ) : ℝ) := by
        rw [← sub_eq_add_neg, sub_le_iff_le_add, div_le_iff₀ hM_pos]; linarith
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have hdiv_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / M + 0 := by
        rw [add_zero, le_div_iff₀ hM_pos]; exact_mod_cast Nat.div_mul_le_self X M
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hasLatDensity_def, ← inv_pow]
  refine (hlim_base.pow d).congr fun X ↦ ?_
  rw [hratio X, div_pow]; push_cast; rfl

private lemma hasLatDensity_zmodMod {d M : ℕ} (hM : 0 < M) (G : Finset (Fin d → ZMod M)) :
    HasLatDensity d {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) ∈ G}
      ((G.card : ℝ) / (M : ℝ) ^ d) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hcoset (u : Fin d → ZMod M) :
      HasLatDensity d {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) = u} (((M : ℝ) ^ d)⁻¹) := by
    let t₀ (i : Fin d) : ℤ := ((u i).val : ℤ)
    have heq : {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) = u} =
        (fun x ↦ t₀ + x) '' {x : Fin d → ℤ | ∀ i : Fin d, (M : ℤ) ∣ x i} := by
      ext t; constructor
      · refine fun ht ↦ ⟨t - t₀, fun i ↦ ?_, by ext i; simp⟩
        rw [Pi.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, congrFun ht i,
          show (t₀ i : ZMod M) = u i by simp [t₀], sub_self]
      · rintro ⟨x, hx, rfl⟩; ext i
        have hx0 : (x i : ZMod M) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hx i)
        simp [t₀, hx0]
    rw [heq]; exact (hasLatDensity_zeroCoset hM).translate t₀
  induction G using Finset.induction_on with
  | empty => simpa using hasLatDensity_empty d
  | @insert u G hu ih =>
    have huni : {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) ∈ insert u G} =
        {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) = u} ∪
          {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) ∈ G} := by ext t; simp [Finset.mem_insert]
    have hdisj : Disjoint {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) = u}
        {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) ∈ G} :=
      Set.disjoint_left.mpr fun _ htu htG ↦ hu (htu ▸ htG)
    rw [huni, Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one, add_div, one_div,
      add_comm]
    exact (hcoset u).union_disjoint hdisj ih

private def approxPatternSet (d r : ℕ) (U : Finset (Fin d → ℤ)) (Y : ℕ) : Set (Fin d → ℤ) :=
  {t | ∀ p : Nat.Primes, (p : ℕ) ≤ Y → ∀ x ∈ U, ∃ i : Fin d, ¬ ((p : ℤ) ^ r ∣ t i + x i)}

private lemma hasLatDensity_approxPatternSet (d r : ℕ) (U : Finset (Fin d → ℤ)) (Y : ℕ) :
    HasLatDensity d (approxPatternSet d r U Y)
      (∏ p ∈ primesUpTo Y,
        (1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))) := by
  classical
  let M : ℕ := ∏ p ∈ primesUpTo Y, (p : ℕ) ^ r
  have hM_pos : 0 < M := prod_primeSet_pos r (primesUpTo Y)
  have : NeZero M := ⟨hM_pos.ne'⟩
  have (p : primesUpTo Y) : NeZero ((p.1 : ℕ) ^ r) := ⟨pow_ne_zero r p.1.prop.ne_zero⟩
  let goodCoord (p : primesUpTo Y) : Finset (PrimeCoord d r p.1) :=
    Finset.univ.filter (fun v ↦ -v ∉ badClassFinset d r U p.1)
  let G : Finset (Fin d → ZMod M) :=
    Finset.univ.filter
      (fun u ↦ ∀ p : primesUpTo Y, crtPrimeSetEquiv d r (primesUpTo Y) u p ∈ goodCoord p)
  have hset_eq : approxPatternSet d r U Y = {t : Fin d → ℤ | (fun i ↦ (t i : ZMod M)) ∈ G} := by
    ext t; simp only [approxPatternSet, Set.mem_ofPred_eq, G, Finset.mem_filter, Finset.mem_univ,
      true_and, goodCoord, badClassFinset, Finset.mem_image, not_exists, not_and]
    constructor
    · intro ht p x hx heq
      obtain ⟨i, hi⟩ := ht p.1 (mem_primesUpTo_iff.mp p.2) x hx
      have hi_eq := congrFun heq i
      rw [Pi.neg_apply, crtPrimeSetEquiv_intCast, eq_neg_iff_add_eq_zero, ← Int.cast_add,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hi_eq
      exact hi (by simpa [Nat.cast_pow, add_comm] using hi_eq)
    · intro ht p hpY x hx; by_contra hall; push Not at hall
      refine ht ⟨p, mem_primesUpTo_iff.mpr hpY⟩ x hx (funext fun i ↦ ?_)
      rw [Pi.neg_apply, crtPrimeSetEquiv_intCast, eq_neg_iff_add_eq_zero, ← Int.cast_add,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [Nat.cast_pow, add_comm] using hall i
  have hG_card : G.card = ∏ p ∈ primesUpTo Y, ((p : ℕ) ^ (d * r) - patternModCount d r U p) := by
    have hbij : G.card =
        Fintype.card (∀ p : primesUpTo Y, {v : PrimeCoord d r p.1 // v ∈ goodCoord p}) := by
      rw [← Fintype.card_coe G]
      refine Fintype.card_of_bijective
        (f := fun u p ↦ ⟨crtPrimeSetEquiv d r (primesUpTo Y) u.1 p,
          (Finset.mem_filter.mp u.2).2 p⟩) ⟨?_, ?_⟩
      · exact fun _ _ heq ↦ Subtype.ext ((crtPrimeSetEquiv d r (primesUpTo Y)).injective
          (funext fun p ↦ congrArg Subtype.val (congrFun heq p)))
      · intro f
        let u := (crtPrimeSetEquiv d r (primesUpTo Y)).symm (fun p ↦ (f p).1)
        refine ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p ↦ ?_⟩⟩,
          funext fun p ↦ Subtype.ext (congrFun
            ((crtPrimeSetEquiv d r (primesUpTo Y)).apply_symm_apply (fun q ↦ (f q).1)) p)⟩
        have hp2 := (f p).2
        rwa [show crtPrimeSetEquiv d r (primesUpTo Y) u p = (f p).1 from
          congrFun ((crtPrimeSetEquiv d r (primesUpTo Y)).apply_symm_apply (fun q ↦ (f q).1)) p]
    rw [hbij, Fintype.card_pi]
    calc ∏ p : primesUpTo Y, Fintype.card {v : PrimeCoord d r p.1 // v ∈ goodCoord p}
        = ∏ p : primesUpTo Y, (goodCoord p).card :=
          Finset.prod_congr rfl fun _ _ ↦ Fintype.card_coe _
      _ = ∏ p : primesUpTo Y, ((p.1 : ℕ) ^ (d * r) - patternModCount d r U p.1) := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          have hcard_univ : Fintype.card (PrimeCoord d r p.1) = (p.1 : ℕ) ^ (d * r) := by
            simp [ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]
          have hneg : (badClassFinset d r U p.1).image (- ·) =
              Finset.univ.filter (fun v : PrimeCoord d r p.1 ↦ -v ∈ badClassFinset d r U p.1) := by
            ext v; exact ⟨fun h ↦ let ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hwv] using hw⟩,
              fun h ↦ Finset.mem_image.mpr ⟨-v, (Finset.mem_filter.mp h).2, neg_neg v⟩⟩
          have hbad_card : (Finset.univ.filter (fun v : PrimeCoord d r p.1 ↦
              -v ∈ badClassFinset d r U p.1)).card = patternModCount d r U p.1 := by
            rw [← hneg, Finset.card_image_of_injective _ neg_injective]; rfl
          have hsplit :=
            (Finset.univ : Finset (PrimeCoord d r p.1)).card_filter_add_card_filter_not
              (fun v ↦ -v ∈ badClassFinset d r U p.1)
          rw [Finset.card_univ, hcard_univ, hbad_card] at hsplit
          change (goodCoord p).card = _; dsimp only [goodCoord]; omega
      _ = ∏ p ∈ primesUpTo Y, ((p : ℕ) ^ (d * r) - patternModCount d r U p) :=
          Finset.prod_coe_sort (primesUpTo Y)
            (fun p ↦ (p : ℕ) ^ (d * r) - patternModCount d r U p)
  have hdens_eq : (G.card : ℝ) / (M : ℝ) ^ d =
      ∏ p ∈ primesUpTo Y, (1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) := by
    have hM_cast : (M : ℝ) ^ d = ∏ p ∈ primesUpTo Y, ((p : ℕ) : ℝ) ^ (d * r) := by
      dsimp only [M]; push_cast; rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]
    rw [hG_card, hM_cast, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp_ne : (((p : ℕ) : ℝ) ^ (d * r)) ≠ 0 := (pow_pos (Nat.cast_pos.mpr p.prop.pos) _).ne'
    rw [Nat.cast_sub (patternModCount_le_pow d r U p), Nat.cast_pow, sub_div, div_self hp_ne]
  rw [hset_eq, ← hdens_eq]; exact hasLatDensity_zmodMod hM_pos G

private lemma card_box_congr_residue_le (d X m : ℕ) (x : Fin d → ℤ) :
    ((boxFinset d X).filter (fun t ↦ ∀ i : Fin d, (m : ℤ) ∣ t i + x i)).card ≤
      ((2 * X) / m + 1) ^ d := by
  classical
  let slice (i : Fin d) : Finset ℤ :=
    (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (fun a ↦ (m : ℤ) ∣ a + x i)
  have hsub : (boxFinset d X).filter (fun t ↦ ∀ i : Fin d, (m : ℤ) ∣ t i + x i) =
      Fintype.piFinset slice := by
    ext t; simp only [Finset.mem_filter, mem_boxFinset_iff, Fintype.mem_piFinset, slice,
      Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hsub, Fintype.card_piFinset]
  calc ∏ i : Fin d, (slice i).card
      ≤ ∏ _ : Fin d, ((2 * X) / m + 1) := Finset.prod_le_prod fun i _ ↦ by
        refine (Finset.card_le_card_of_injOn (fun a ↦ (a + (X : ℤ)).toNat / m) ?_ ?_).trans_eq
          (Finset.card_range _)
        · intro a ha
          simp only [slice, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
          rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
          exact Nat.div_le_div_right (by omega)
        · intro a ha b hb heq
          dsimp only at heq
          simp only [slice, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
          let u := (a + (X : ℤ)).toNat; let v := (b + (X : ℤ)).toNat
          have hdvd : (m : ℤ) ∣ (u : ℤ) - (v : ℤ) := by
            rw [show (u : ℤ) = a + X by omega, show (v : ℤ) = b + X by omega,
              show a + (X : ℤ) - (b + X) = (a + x i) - (b + x i) by ring]
            exact dvd_sub ha.2 hb.2
          have hmod : u % m = v % m := by
            rcases le_total u v with huv | hvu
            · have hd : m ∣ v - u := Int.natCast_dvd_natCast.mp (by
                rw [Int.ofNat_sub huv]; simpa using dvd_neg.mpr hdvd)
              exact (Nat.modEq_iff_dvd' huv).mpr hd
            · have hd : m ∣ u - v := Int.natCast_dvd_natCast.mp (by
                rw [Int.ofNat_sub hvu]; exact hdvd)
              exact ((Nat.modEq_iff_dvd' hvu).mpr hd).symm
          have : u = v := by
            change u / m = v / m at heq
            rw [← Nat.div_add_mod u m, ← Nat.div_add_mod v m, heq, hmod]
          omega
    _ = ((2 * X) / m + 1) ^ d := by simp

private lemma tail_pattern_box_bound {d r : ℕ} (hdr : 1 < d * r) (U : Finset (Fin d → ℤ))
    (Y X : ℕ) :
    let M_U := U.sup (fun x ↦ Finset.univ.sup (fun i : Fin d ↦ (x i).natAbs))
    let P_le := (Finset.Iic X).filter (fun p ↦ p.Prime ∧ Y < p ∧ p ^ r ≤ X)
    let P_gt :=
      (Finset.Iic (X + M_U)).filter (fun p ↦ p.Prime ∧ Y < p ∧ X < p ^ r ∧ p ^ r ≤ X + M_U)
    ((approxPatternSet d r U Y ∩ boxSet d X).ncard : ℝ) -
      ((patternSet d r U ∅ ∩ boxSet d X).ncard : ℝ) ≤
      (U.card : ℝ) * (3 : ℝ) ^ d * (X : ℝ) ^ d * (∑ p ∈ P_le, (((p : ℝ) ^ (d * r))⁻¹)) +
      (U.card : ℝ) * (2 : ℝ) ^ d * (P_gt.card : ℝ) + (U.card : ℝ) := by
  classical
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdr)
  let M_U := U.sup (fun x ↦ Finset.univ.sup (fun i : Fin d ↦ (x i).natAbs))
  let P_le := (Finset.Iic X).filter (fun p ↦ p.Prime ∧ Y < p ∧ p ^ r ≤ X)
  let P_gt :=
    (Finset.Iic (X + M_U)).filter (fun p ↦ p.Prime ∧ Y < p ∧ X < p ^ r ∧ p ^ r ≤ X + M_U)
  let B (P : Finset ℕ) : Finset (Fin d → ℤ) := P.biUnion fun p ↦
    U.biUnion fun x ↦ (boxFinset d X).filter (fun t ↦ ∀ i : Fin d, (p : ℤ) ^ r ∣ t i + x i)
  let B_zero : Finset (Fin d → ℤ) := U.image (fun x ↦ -x)
  have hcover : (approxPatternSet d r U Y ∩ boxSet d X) ⊆
      (patternSet d r U ∅ ∩ boxSet d X) ∪
        ((B P_le ∪ B P_gt ∪ B_zero : Finset _) : Set (Fin d → ℤ)) := by
    intro t ⟨ht_approx, ht_box⟩
    by_cases ht_pat : t ∈ patternSet d r U ∅
    · exact Or.inl ⟨ht_pat, ht_box⟩
    · refine Or.inr ?_; rw [mem_patternSet_iff, not_and] at ht_pat
      have hnot : ¬ ∀ x ∈ U, t + x ∈ rFreeSet d r := fun h ↦ ht_pat h (fun _ hy ↦ by simp at hy)
      push Not at hnot; obtain ⟨x, hxU, hx_nr⟩ := hnot
      rw [notMem_rFreeSet_iff, mem_nonRFreeSet_iff] at hx_nr; obtain ⟨p, hp, hdiv⟩ := hx_nr
      have hpY : Y < p := by
        by_contra hle; push Not at hle
        exact (ht_approx ⟨p, hp⟩ hle x hxU).elim fun i hi ↦ hi (hdiv i)
      rw [mem_boxSet_iff] at ht_box
      have hMU (i : Fin d) : (x i).natAbs ≤ M_U :=
        (Finset.le_sup (f := fun j ↦ (x j).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun y ↦ Finset.univ.sup (fun j ↦ (y j).natAbs)) hxU)
      rcases le_or_gt (p ^ r) X with hprX | hXpr
      · refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
            ⟨Finset.mem_Iic.mpr (le_trans (Nat.le_self_pow hr_pos.ne' p) hprX), hp, hpY, hprX⟩,
            Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr
              ⟨mem_boxFinset_iff.mpr ht_box, hdiv⟩⟩⟩)))
      · rcases le_or_gt (p ^ r) (X + M_U) with hprXM | hXMpr
        · refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
              ⟨Finset.mem_Iic.mpr (le_trans (Nat.le_self_pow hr_pos.ne' p) hprXM),
                hp, hpY, hXpr, hprXM⟩,
              Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr
                ⟨mem_boxFinset_iff.mpr ht_box, hdiv⟩⟩⟩)))
        · refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxU, ?_⟩))
          ext i; have hti := ht_box i; have hxi := hMU i
          have hadd0 : t i + x i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt
            (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by simpa [Nat.cast_pow] using hdiv i)))
            ((by omega : (t i + x i).natAbs ≤ X + M_U).trans_lt hXMpr))
          rw [Pi.neg_apply]; exact (eq_neg_of_add_eq_zero_left hadd0).symm
  have hnc_le : (approxPatternSet d r U Y ∩ boxSet d X).ncard ≤
      (patternSet d r U ∅ ∩ boxSet d X).ncard + (B P_le ∪ B P_gt ∪ B_zero).card := by
    calc (approxPatternSet d r U Y ∩ boxSet d X).ncard
        ≤ ((patternSet d r U ∅ ∩ boxSet d X) ∪
            ((B P_le ∪ B P_gt ∪ B_zero : Finset _) : Set (Fin d → ℤ))).ncard :=
          Set.ncard_le_ncard hcover (((boxFinset d X).finite_toSet.subset
            Set.inter_subset_right).union (Finset.finite_toSet _))
      _ ≤ _ := (Set.ncard_union_le _ _).trans_eq (by rw [Set.ncard_coe_finset])
  have hunion_card : ((B P_le ∪ B P_gt ∪ B_zero).card : ℝ) ≤
      ((B P_le).card : ℝ) + ((B P_gt).card : ℝ) + (B_zero.card : ℝ) := by
    exact_mod_cast (Finset.card_union_le (B P_le ∪ B P_gt) B_zero).trans
      (Nat.add_le_add_right (Finset.card_union_le (B P_le) (B P_gt)) _)
  have hB_le : ((B P_le).card : ℝ) ≤
      (U.card : ℝ) * (3 : ℝ) ^ d * (X : ℝ) ^ d * ∑ p ∈ P_le, (((p : ℝ) ^ (d * r))⁻¹) := by
    have hnat : (B P_le).card ≤ ∑ p ∈ P_le, ∑ _ ∈ U, ((2 * X) / p ^ r + 1) ^ d :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun p _ ↦ (Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun x _ ↦ card_box_congr_residue_le d X (p ^ r) x))
    have hreal : ((B P_le).card : ℝ) ≤
        ∑ p ∈ P_le, (U.card : ℝ) * (((2 * X) / p ^ r + 1 : ℕ) : ℝ) ^ d := by
      have h1 : ((B P_le).card : ℝ) ≤ (∑ p ∈ P_le, ∑ _ ∈ U, ((2 * X) / p ^ r + 1) ^ d : ℕ) := by
        exact_mod_cast hnat
      push_cast at h1; simpa [Finset.sum_const, nsmul_eq_mul] using h1
    calc ((B P_le).card : ℝ)
        ≤ ∑ p ∈ P_le, (U.card : ℝ) * (((2 * X) / p ^ r + 1 : ℕ) : ℝ) ^ d := hreal
      _ ≤ ∑ p ∈ P_le, (U.card : ℝ) * ((3 : ℝ) ^ d * (X : ℝ) ^ d * (((p : ℝ) ^ (d * r))⁻¹)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_mem := Finset.mem_filter.mp hp
          have hpr_pos : (0 : ℝ) < (p : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hp_mem.2.1.pos) r
          have h1_le : (1 : ℝ) ≤ (X : ℝ) / (p : ℝ) ^ r :=
            (one_le_div hpr_pos).mpr (by exact_mod_cast hp_mem.2.2.2)
          have hdiv_le : (((2 * X) / (p ^ r) : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (p : ℝ) ^ r := by
            rw [le_div_iff₀ hpr_pos]; exact_mod_cast Nat.div_mul_le_self (2 * X) (p ^ r)
          have hsum3 : 2 * (X : ℝ) / (p : ℝ) ^ r + (X : ℝ) / (p : ℝ) ^ r =
              3 * (X : ℝ) / (p : ℝ) ^ r := by ring
          have hpow_le : (((2 * X) / (p ^ r) + 1 : ℕ) : ℝ) ^ d ≤
              (3 * (X : ℝ) / (p : ℝ) ^ r) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by rw [Nat.cast_add, Nat.cast_one]; linarith) d
          refine mul_le_mul_of_nonneg_left (hpow_le.trans_eq ?_) (Nat.cast_nonneg _)
          rw [div_pow, mul_pow, ← pow_mul, mul_comm r d, div_eq_mul_inv]
      _ = (U.card : ℝ) * (3 : ℝ) ^ d * (X : ℝ) ^ d * ∑ p ∈ P_le, (((p : ℝ) ^ (d * r))⁻¹) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB_gt : ((B P_gt).card : ℝ) ≤ (U.card : ℝ) * (2 : ℝ) ^ d * (P_gt.card : ℝ) := by
    have hnat : (B P_gt).card ≤ ∑ p ∈ P_gt, ∑ _ ∈ U, 2 ^ d :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun p hp ↦ (Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun x _ ↦ by
          have hpr_gt : X < p ^ r := (Finset.mem_filter.mp hp).2.2.2.1
          have hdiv_lt : (2 * X) / p ^ r < 2 := Nat.div_lt_of_lt_mul (by omega)
          exact (card_box_congr_residue_le d X (p ^ r) x).trans
            (Nat.pow_le_pow_left (by omega) d)))
    have h1 : ((B P_gt).card : ℝ) ≤ (∑ p ∈ P_gt, ∑ _ ∈ U, 2 ^ d : ℕ) := by exact_mod_cast hnat
    push_cast at h1
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using h1
  have hB_zero : (B_zero.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_image_le
  have hnc_real : ((approxPatternSet d r U Y ∩ boxSet d X).ncard : ℝ) ≤
      ((patternSet d r U ∅ ∩ boxSet d X).ncard : ℝ) + ((B P_le ∪ B P_gt ∪ B_zero).card : ℝ) := by
    exact_mod_cast hnc_le
  linarith

private lemma tendsto_two_mul_add_one_pow {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun X : ℕ ↦ (2 * (X : ℝ) + 1) ^ d) atTop atTop :=
  (tendsto_pow_atTop (by omega : d ≠ 0)).comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds)

private lemma tail_P_gt_tendsto_zero {d r : ℕ} (hdr : 1 < d * r) (M_U : ℕ) :
    Tendsto (fun X : ℕ ↦
      (((Finset.Iic (X + M_U)).filter (fun p ↦ p.Prime ∧ X < p ^ r ∧ p ^ r ≤ X + M_U)).card : ℝ) /
        (2 * (X : ℝ) + 1) ^ d) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdr)
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hdr)
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · have hbound (X : ℕ) :
        (((Finset.Iic (X + M_U)).filter
            (fun p ↦ p.Prime ∧ X < p ^ 1 ∧ p ^ 1 ≤ X + M_U)).card : ℝ) ≤ (M_U : ℝ) := by
      have hsub : (Finset.Iic (X + M_U)).filter (fun p ↦ p.Prime ∧ X < p ^ 1 ∧ p ^ 1 ≤ X + M_U) ⊆
          Finset.Ioc X (X + M_U) := fun p hp ↦ by
        have h := (Finset.mem_filter.mp hp).2; rw [pow_one] at h; exact Finset.mem_Ioc.mpr h.2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (by simp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_two_mul_add_one_pow hd1))
      (fun _ ↦ by positivity) (fun X ↦ div_le_div_of_nonneg_right (hbound X) (by positivity))
  · have hbound (X : ℕ) :
        (((Finset.Iic (X + M_U)).filter
            (fun p ↦ p.Prime ∧ X < p ^ r ∧ p ^ r ≤ X + M_U)).card : ℝ) ≤
          (Nat.sqrt (X + M_U) : ℝ) + 1 := by
      have hsub : (Finset.Iic (X + M_U)).filter (fun p ↦ p.Prime ∧ X < p ^ r ∧ p ^ r ≤ X + M_U) ⊆
          Finset.range (Nat.sqrt (X + M_U) + 1) := fun p hp ↦ by
        have h := (Finset.mem_filter.mp hp).2
        have hp_sq : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right h.1.pos hr2
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by nlinarith [h.2.2])))
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hsqrt_tend :
        Tendsto (fun X : ℕ ↦ (√(2 * (X : ℝ)))⁻¹ + (2 * (X : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h1 := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      have h2 := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop (max M_U 1)] with X hX
    have hXM : M_U ≤ X := (le_max_left _ _).trans hX
    have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hden_pow : (2 * (X : ℝ) + 1) ≤ (2 * (X : ℝ) + 1) ^ d := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * (X : ℝ) + 1) hd1
    have hsqrt_le : (Nat.sqrt (X + M_U) : ℝ) ≤ √(2 * (X : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
      exact_mod_cast (Nat.sqrt_le' (X + M_U)).trans (by omega)
    have hsq : √(2 * (X : ℝ)) / (2 * (X : ℝ) + 1) ≤ (√(2 * (X : ℝ)))⁻¹ := by
      have hs : 0 < √(2 * (X : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      calc √(2 * (X : ℝ)) / (2 * (X : ℝ) + 1)
          ≤ √(2 * (X : ℝ)) / (2 * (X : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
        _ = √(2 * (X : ℝ)) / (√(2 * (X : ℝ)) * √(2 * (X : ℝ))) := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = (√(2 * (X : ℝ)))⁻¹ := by rw [div_mul_cancel_left₀ hs.ne']
    calc (((Finset.Iic (X + M_U)).filter
            (fun p ↦ p.Prime ∧ X < p ^ r ∧ p ^ r ≤ X + M_U)).card : ℝ) / (2 * (X : ℝ) + 1) ^ d
        ≤ (√(2 * (X : ℝ)) + 1) / (2 * (X : ℝ) + 1) ^ d :=
          div_le_div_of_nonneg_right (by linarith [hbound X, hsqrt_le]) (by positivity)
      _ ≤ (√(2 * (X : ℝ)) + 1) / (2 * (X : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_pow
      _ ≤ (√(2 * (X : ℝ)))⁻¹ + (2 * (X : ℝ) + 1)⁻¹ := by
          rw [add_div, one_div]; exact add_le_add hsq le_rfl

/-- Density formula for avoiding a finite pattern $U \subseteq \mathbb{Z}^d$ when $dr > 1$:
$\mathrm{dens}(\{t \in \mathbb{Z}^d : t + U \subseteq \mathcal{V}_{d,r}\}) =
\prod_p (1 - c_U(p)/p^{dr})$. -/
theorem hasLatDensity_patternAvoid {d r : ℕ} (hdr : 1 < d * r) (U : Finset (Fin d → ℤ)) :
    HasLatDensity d (patternSet d r U ∅) (patternAvoidProb d r U) := by
  classical
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdr
  let L := patternAvoidProb d r U
  let M_U := U.sup (fun x ↦ Finset.univ.sup (fun i : Fin d ↦ (x i).natAbs))
  let L_Y (Y : ℕ) := ∏ p ∈ primesUpTo Y,
    (1 - (patternModCount d r U p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
  let tailFn (Y : ℕ) := ∑' p : Nat.Primes,
    if (Y : ℝ) < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0
  let gtCard (X : ℕ) :=
    ((Finset.Iic (X + M_U)).filter (fun p ↦ p.Prime ∧ X < p ^ r ∧ p ^ r ≤ X + M_U)).card
  have hL_Y_tend : Tendsto L_Y atTop (𝓝 L) := by
    have hprod := hasProd_patternAvoid d r U
    rw [patternAvoid_prob_eq_tprod, HasProd, SummationFilter.unconditional_filter,
      Metric.tendsto_atTop] at hprod
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨s, hs⟩ := hprod ε hε
    exact ⟨s.sup (fun p ↦ (p : ℕ)), fun Y hY ↦ hs (primesUpTo Y) fun p hp ↦
      mem_primesUpTo_iff.mpr ((Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hp).trans hY)⟩
  have htail_tend : Tendsto (fun Y : ℕ ↦ (U.card : ℝ) * (3 : ℝ) ^ d * tailFn Y) atTop (𝓝 0) := by
    have hs_real : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
    have h0 : Tendsto (fun Y : ℕ ↦ (U.card : ℝ) * (3 : ℝ) ^ d *
        ((Y : ℝ) ^ (-((d * r : ℕ) : ℝ)) +
          (Y : ℝ) ^ (1 - ((d * r : ℕ) : ℝ)) / (((d * r : ℕ) : ℝ) - 1))) atTop (𝓝 0) := by
      have ht1 := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < ((d * r : ℕ) : ℝ))).comp
        tendsto_natCast_atTop_atTop
      have ht2 : Tendsto (fun Y : ℕ ↦ (Y : ℝ) ^ (1 - ((d * r : ℕ) : ℝ))) atTop (𝓝 0) := by
        rw [show (1 - ((d * r : ℕ) : ℝ)) = -(((d * r : ℕ) : ℝ) - 1) by ring]
        exact (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < ((d * r : ℕ) : ℝ) - 1)).comp
          tendsto_natCast_atTop_atTop
      simpa using (ht1.add (ht2.div_const _)).const_mul ((U.card : ℝ) * (3 : ℝ) ^ d)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by
        split_ifs <;> positivity)) ?_
    filter_upwards [eventually_ge_atTop 1] with Y hY
    exact mul_le_mul_of_nonneg_left
      (tsum_prime_gt_rpow_inv_le (by exact_mod_cast hY) hs_real) (by positivity)
  rw [hasLatDensity_def, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp hL_Y_tend (ε / 4) (by linarith)
  obtain ⟨Y₂, hY₂⟩ := Metric.tendsto_atTop.mp htail_tend (ε / 4) (by linarith)
  let Y := max Y₁ Y₂
  have hLY_close : |L_Y Y - L| < ε / 4 := hY₁ Y (le_max_left _ _)
  have htailY_small : (U.card : ℝ) * (3 : ℝ) ^ d * tailFn Y < ε / 4 := by
    have h2 := hY₂ Y (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ by split_ifs <;> positivity))] at h2
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp (hasLatDensity_approxPatternSet d r U Y)
    (ε / 4) (by linarith)
  have herr_tend : Tendsto (fun X : ℕ ↦
      (U.card : ℝ) * (2 : ℝ) ^ d * (gtCard X : ℝ) / (2 * (X : ℝ) + 1) ^ d +
        (U.card : ℝ) / (2 * (X : ℝ) + 1) ^ d) atTop (𝓝 0) := by
    have hgt := (tail_P_gt_tendsto_zero hdr M_U).const_mul ((U.card : ℝ) * (2 : ℝ) ^ d)
    have hcon :=
      (tendsto_const_nhds (x := (U.card : ℝ))).div_atTop (tendsto_two_mul_add_one_pow hd1)
    simpa [gtCard, mul_div_assoc] using hgt.add hcon
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp herr_tend (ε / 4) (by linarith)
  refine ⟨max X₁ X₂, fun X hX ↦ ?_⟩
  have hX_approx : |((approxPatternSet d r U Y ∩ boxSet d X).ncard : ℝ) /
      (2 * (X : ℝ) + 1) ^ d - L_Y Y| < ε / 4 := hX₁ X ((le_max_left _ _).trans hX)
  have hX_err : (U.card : ℝ) * (2 : ℝ) ^ d * (gtCard X : ℝ) / (2 * (X : ℝ) + 1) ^ d +
      (U.card : ℝ) / (2 * (X : ℝ) + 1) ^ d < ε / 4 := by
    have h2 := hX₂ X ((le_max_right _ _).trans hX)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  have hpat_sub : patternSet d r U ∅ ∩ boxSet d X ⊆ approxPatternSet d r U Y ∩ boxSet d X :=
    fun t hmem ↦ ⟨fun p _ x hx ↦
      (mem_rFreeSet_iff.mp ((mem_patternSet_iff.mp hmem.1).1 x hx)) p.1 p.2, hmem.2⟩
  have hpat_le : ((patternSet d r U ∅ ∩ boxSet d X).ncard : ℝ) ≤
      ((approxPatternSet d r U Y ∩ boxSet d X).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hpat_sub
      ((boxFinset d X).finite_toSet.subset Set.inter_subset_right)
  have hP_le_tsum : ∑ p ∈ (Finset.Iic X).filter (fun p ↦ p.Prime ∧ Y < p ∧ p ^ r ≤ X),
      (((p : ℝ) ^ (d * r))⁻¹) ≤ tailFn Y := by
    let P_le := (Finset.Iic X).filter (fun p ↦ p.Prime ∧ Y < p ∧ p ^ r ≤ X)
    let P_pr : Finset Nat.Primes := P_le.attach.map
      ⟨fun p : {n // n ∈ P_le} ↦ (⟨p.1, (Finset.mem_filter.mp p.2).2.1⟩ : Nat.Primes),
        fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩
    have hsum_eq : ∑ p ∈ P_le, (((p : ℝ) ^ (d * r))⁻¹) = ∑ p ∈ P_pr,
        if (Y : ℝ) < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0 := by
      rw [Finset.sum_map]; symm
      rw [← Finset.sum_attach P_le (fun p ↦ (((p : ℝ) ^ (d * r))⁻¹))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hpY : (Y : ℝ) < (p.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp p.2).2.2.1
      change (if (Y : ℝ) < (p.1 : ℝ) then ((p.1 : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0) = _
      rw [ite_eq_left hpY, Real.rpow_natCast]
    rw [hsum_eq]; exact (summable_prime_gt_rpow_inv Y (by exact_mod_cast hdr)).sum_le_tsum P_pr
      fun _ _ ↦ by split_ifs <;> positivity
  have hden_pos : (0 : ℝ) < (2 * (X : ℝ) + 1) ^ d := by positivity
  have hdiff_box :
      |((patternSet d r U ∅ ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d -
        ((approxPatternSet d r U Y ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d| ≤
      (U.card : ℝ) * (3 : ℝ) ^ d * tailFn Y +
        ((U.card : ℝ) * (2 : ℝ) ^ d * (gtCard X : ℝ) / (2 * (X : ℝ) + 1) ^ d +
          (U.card : ℝ) / (2 * (X : ℝ) + 1) ^ d) := by
    rw [← sub_div, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpat_le)
      hden_pos.le), ← neg_div, neg_sub, div_le_iff₀ hden_pos]
    have hP_gt_sub :
        (Finset.Iic (X + M_U)).filter (fun p ↦ p.Prime ∧ Y < p ∧ X < p ^ r ∧ p ^ r ≤ X + M_U) ⊆
          (Finset.Iic (X + M_U)).filter (fun p ↦ p.Prime ∧ X < p ^ r ∧ p ^ r ≤ X + M_U) :=
      fun _ hp ↦ let h := Finset.mem_filter.mp hp; Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.2⟩
    have htail_bound : ((approxPatternSet d r U Y ∩ boxSet d X).ncard : ℝ) -
        ((patternSet d r U ∅ ∩ boxSet d X).ncard : ℝ) ≤
        (U.card : ℝ) * (3 : ℝ) ^ d * (X : ℝ) ^ d * tailFn Y +
          (U.card : ℝ) * (2 : ℝ) ^ d * (gtCard X : ℝ) + (U.card : ℝ) := by
      have htb := tail_pattern_box_bound hdr U Y X; dsimp only at htb
      have h1 : (U.card : ℝ) * (3 : ℝ) ^ d * (X : ℝ) ^ d *
          (∑ p ∈ (Finset.Iic X).filter (fun p ↦ p.Prime ∧ Y < p ∧ p ^ r ≤ X),
            (((p : ℝ) ^ (d * r))⁻¹)) ≤ (U.card : ℝ) * (3 : ℝ) ^ d * (X : ℝ) ^ d * tailFn Y := by
        gcongr
      have h2 : (U.card : ℝ) * (2 : ℝ) ^ d * (((Finset.Iic (X + M_U)).filter
            (fun p ↦ p.Prime ∧ Y < p ∧ X < p ^ r ∧ p ^ r ≤ X + M_U)).card : ℝ) ≤
          (U.card : ℝ) * (2 : ℝ) ^ d * (gtCard X : ℝ) := by
        gcongr; exact_mod_cast Finset.card_le_card hP_gt_sub
      linarith
    have hX_pow : (X : ℝ) ^ d ≤ (2 * (X : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) d
    have htsum_nn : 0 ≤ tailFn Y := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    calc ((approxPatternSet d r U Y ∩ boxSet d X).ncard : ℝ) -
          ((patternSet d r U ∅ ∩ boxSet d X).ncard : ℝ)
        ≤ (U.card : ℝ) * (3 : ℝ) ^ d * (X : ℝ) ^ d * tailFn Y +
            (U.card : ℝ) * (2 : ℝ) ^ d * (gtCard X : ℝ) + (U.card : ℝ) := htail_bound
      _ ≤ (U.card : ℝ) * (3 : ℝ) ^ d * (2 * (X : ℝ) + 1) ^ d * tailFn Y +
            (U.card : ℝ) * (2 : ℝ) ^ d * (gtCard X : ℝ) + (U.card : ℝ) := by gcongr
      _ = _ := by field_simp [hden_pos.ne']; ring
  rw [Real.dist_eq]
  have htri := (abs_sub_le _ ((approxPatternSet d r U Y ∩ boxSet d X).ncard / (2 * (X : ℝ) + 1) ^ d)
    L).trans (add_le_add hdiff_box ((abs_sub_le _ (L_Y Y) L).trans (add_le_add hX_approx.le
    hLY_close.le)))
  linarith

/-- **Finite-pattern density and Euler-product formula** (`prop:patterns`):
for finite $T, T' \subseteq \mathbb{Z}^d$ and $dr > 1$,
$\mathrm{dens}(\{t \in \mathbb{Z}^d : t + T \subseteq \mathcal{V}_{d,r},\;
t + T' \subseteq \mathcal{W}_{d,r}\}) = \mathbb{P}(T \subseteq \mathcal{V}_\omega,\;
T' \subseteq \mathcal{W}_\omega) = \sum_{A \subseteq T'} (-1)^{\#A} \prod_p
(1 - c_{T \cup A}(p) / p^{dr})$. -/
theorem hasLatDensity_patternSet_and_eq_modelProb {d r : ℕ} (hdr : 1 < d * r)
    (T T' : Finset (Fin d → ℤ)) :
    HasLatDensity d (patternSet d r T T') ((modelProb d r).real (patternEvent d r T T')) ∧
      (modelProb d r).real (patternEvent d r T T') =
        ∑ A ∈ T'.powerset, (-1 : ℝ) ^ A.card *
          ∏' p : Nat.Primes,
            (1 - (patternModCount d r (T ∪ A) p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) := by
  induction T' using Finset.induction_on generalizing T with
  | empty =>
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      Finset.union_empty, patternAvoid_prob_eq_tprod]
    exact ⟨hasLatDensity_patternAvoid hdr T, rfl⟩
  | @insert a T' ha ih =>
    obtain ⟨hd1, heq1⟩ := ih T; obtain ⟨hd2, heq2⟩ := ih (insert a T)
    have hset_sub : patternSet d r (insert a T) T' ⊆ patternSet d r T T' := fun t ht ↦ by
      rw [mem_patternSet_iff] at ht ⊢
      exact ⟨fun x hx ↦ ht.1 x (Finset.mem_insert_of_mem hx), ht.2⟩
    have hset_sdiff :
        patternSet d r T (insert a T') = patternSet d r T T' \ patternSet d r (insert a T) T' := by
      ext t; simp only [Set.mem_sdiff, mem_patternSet_iff, Finset.mem_insert, forall_eq_or_imp]
      exact ⟨fun ⟨hT, ha_nr, hT'⟩ ↦ ⟨⟨hT, hT'⟩, fun ⟨⟨ha_r, _⟩, _⟩ ↦
          notMem_rFreeSet_iff.mpr ha_nr ha_r⟩,
        fun ⟨⟨hT, hT'⟩, hnot⟩ ↦ ⟨hT, by_contra fun ha_not ↦
          hnot ⟨⟨by rwa [← notMem_rFreeSet_iff, not_not] at ha_not, hT⟩, hT'⟩, hT'⟩⟩
    have hev_sub : patternEvent d r (insert a T) T' ⊆ patternEvent d r T T' := fun ω hω ↦ by
      rw [mem_patternEvent_iff] at hω ⊢
      exact ⟨fun x hx ↦ hω.1 x (Finset.mem_insert_of_mem hx), hω.2⟩
    have hev_sdiff : patternEvent d r T (insert a T') =
        patternEvent d r T T' \ patternEvent d r (insert a T) T' := by
      ext ω; simp only [Set.mem_sdiff, mem_patternEvent_iff, Finset.mem_insert, forall_eq_or_imp,
        randomRFree_def, Set.mem_compl_iff]; tauto
    have hprob_sdiff : (modelProb d r).real (patternEvent d r T (insert a T')) =
        (modelProb d r).real (patternEvent d r T T') -
          (modelProb d r).real (patternEvent d r (insert a T) T') := by
      rw [hev_sdiff, measureReal_sdiff hev_sub (measurableSet_patternEvent d r (insert a T) T')
        (measure_ne_top _ _)]
    have hsum_ins :
        ∑ A ∈ (insert a T').powerset, (-1 : ℝ) ^ A.card *
            ∏' p : Nat.Primes,
              (1 - (patternModCount d r (T ∪ A) p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) =
          (∑ A ∈ T'.powerset, (-1 : ℝ) ^ A.card *
              ∏' p : Nat.Primes,
                (1 - (patternModCount d r (T ∪ A) p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))) -
            ∑ A ∈ T'.powerset, (-1 : ℝ) ^ A.card *
              ∏' p : Nat.Primes,
                (1 - (patternModCount d r (insert a T ∪ A) p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) := by
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
        rw [Finset.card_insert_of_notMem haA, pow_succ, mul_neg_one, neg_mul_eq_neg_mul]
        congr 2; rw [Finset.insert_union, Finset.union_insert]
      · exact fun A hA B hB hab ↦ (Finset.insert_injOn_notMem a)
          (fun h ↦ ha (Finset.mem_powerset.mp hA h))
          (fun h ↦ ha (Finset.mem_powerset.mp hB h)) hab
      · rw [Finset.disjoint_left]; rintro A hA hAim
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAim
        exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    exact ⟨by rw [hset_sdiff, hprob_sdiff]; exact hd1.sdiff hset_sub hd2,
      by rw [hprob_sdiff, heq1, heq2, hsum_ins]⟩

/-- The density of $r$-free lattice points is $\mathrm{dens}(\mathcal{V}_{d,r}) = \zeta(dr)^{-1}$
whenever $dr > 1$. -/
theorem hasLatDensity_rFreeSet {d r : ℕ} (hdr : 1 < d * r) :
    HasLatDensity d (rFreeSet d r) (zetaReal ((d * r : ℕ) : ℝ))⁻¹ := by
  have hset : patternSet d r {0} ∅ = rFreeSet d r := by ext t; simp [mem_patternSet_iff]
  have hprob : patternAvoidProb d r {0} = (zetaReal ((d * r : ℕ) : ℝ))⁻¹ := by
    rw [patternAvoidProb_def, ← tprod_inv_zetaReal (by exact_mod_cast hdr : (1 : ℝ) < (d * r : ℕ))]
    refine tprod_congr fun p ↦ ?_
    rw [patternModCount_singleton, Nat.cast_one, one_div,
      ← Real.rpow_natCast ((p : ℕ) : ℝ) (d * r), Real.rpow_neg (Nat.cast_nonneg _)]
  rw [← hset, ← hprob]; exact hasLatDensity_patternAvoid hdr {0}

/-- The model probability $\mathbb{P}(0 \in \mathcal{V}_\omega)$ equals $\zeta(dr)^{-1}$
whenever $dr > 1$. -/
theorem modelProb_zero_mem_randomRFree {d r : ℕ} (hdr : 1 < d * r) :
    (modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomRFree d r ω} =
      (zetaReal ((d * r : ℕ) : ℝ))⁻¹ := by
  have hev : {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomRFree d r ω} =
      patternEvent d r {0} ∅ := by ext ω; simp [mem_patternEvent_iff]
  rw [hev, patternAvoid_prob_eq_tprod, patternAvoidProb_def,
    ← tprod_inv_zetaReal (by exact_mod_cast hdr : (1 : ℝ) < (d * r : ℕ))]
  refine tprod_congr fun p ↦ ?_
  rw [patternModCount_singleton, Nat.cast_one, one_div,
    ← Real.rpow_natCast ((p : ℕ) : ℝ) (d * r), Real.rpow_neg (Nat.cast_nonneg _)]

/-- The density of non-$r$-free lattice points is
$\mathrm{dens}(\mathcal{W}_{d,r}) = 1 - \zeta(dr)^{-1}$ whenever $dr > 1$. -/
theorem hasLatDensity_nonRFreeSet {d r : ℕ} (hdr : 1 < d * r) :
    HasLatDensity d (nonRFreeSet d r) (1 - (zetaReal ((d * r : ℕ) : ℝ))⁻¹) := by
  rw [← compl_rFreeSet]; exact (hasLatDensity_rFreeSet hdr).compl

end PatternDensity

end Papers.arxiv_2609_25457
